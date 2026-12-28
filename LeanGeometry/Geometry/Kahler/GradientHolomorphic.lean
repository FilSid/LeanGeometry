module

public import LeanGeometry.Geometry.Kahler.GradientTrajectory
import LeanGeometry.Geometry.Kahler.FlowVariation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-! # Holomorphicity of the time maps of a gradient flow

For a holomorphic vector field the linearized real equation commutes
with every complex scalar. Local uniqueness propagates complex linearity
of the spatial derivative from the identity map. Changes of the output
chart preserve the conclusion.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Set
open scoped ContDiff Manifold Topology NNReal

section Regularity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {u : E → F} {z : E}

private theorem complex_of_smul (hd : DifferentiableAt ℝ u z)
    (hm : ∀ (a : ℂ) v, fderiv ℝ u z (a • v) = a • fderiv ℝ u z v) :
    DifferentiableAt ℂ u z := by
  let L : E →L[ℂ] F := {
    toFun := fderiv ℝ u z
    map_add' := map_add _
    map_smul' := hm
    cont := (fderiv ℝ u z).continuous }
  exact (differentiableAt_iff_restrictScalars ℝ hd).mpr ⟨L, rfl⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private theorem real_regularity {k : WithTop ℕ∞}
    (hd : ContDiffAt ℝ k (fderiv ℝ u) z)
    (hc : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ u x) : ContDiffAt ℝ k (fderiv ℂ u) z := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ
  have hi : Function.Injective R := (ContinuousLinearMap.restrictScalarsIsometry ℂ E F ℝ ℝ).injective
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  apply (L.contDiff.contDiffAt.comp z hd).congr_of_eventuallyEq
  filter_upwards [hc] with x hx
  rw [Function.comp_apply, hx.fderiv_restrictScalars ℝ]
  exact (hL _).symm

/-- Complex differentiability together with real C² regularity gives
complex C² regularity. The symmetry of the real Hessian supplies
linearity in its second complex argument. -/
private theorem complex_regularity (hd : ContDiffAt ℝ 2 u z)
    (hc : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ u x) : ContDiffAt ℂ 2 u z := by
  have hD : ContDiffAt ℝ 1 (fderiv ℂ u) z :=
    real_regularity (hd.fderiv_right (m := 1) (by norm_num)) hc
  have hD' : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ (fderiv ℂ u) x := by
    filter_upwards [hd.eventually (by simp), hD.eventually (by simp), hc.eventually_nhds]
      with x hx hdx hcx
    have hreal := hdx.differentiableAt_one
    have hs (v w : E) :
        fderiv ℝ (fderiv ℂ u) x v w = fderiv ℝ (fderiv ℝ u) x v w := by
      let R := ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ
      have he : fderiv ℝ u =ᶠ[𝓝 x] R ∘ (fderiv ℂ u) :=
        hcx.mono fun y hy ↦ hy.fderiv_restrictScalars ℝ
      rw [he.fderiv_eq, (R.hasFDerivAt.comp x hreal.hasFDerivAt).fderiv]
      rfl
    apply complex_of_smul hreal
    intro a v
    apply ContinuousLinearMap.ext
    intro w
    rw [_root_.smul_apply, hs, (hx.isSymmSndFDerivAt (by simp)).eq, ← hs, map_smul,
      hs, (hx.isSymmSndFDerivAt (by simp)).eq]
    exact congrArg (a • ·) (hs v w).symm
  refine (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
    ⟨fderiv ℂ u, ⟨_, hc, fun _ h ↦ h.hasFDerivAt⟩, ?_⟩
  refine (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr
    ⟨fderiv ℂ (fderiv ℂ u), ⟨_, hD', fun _ h ↦ h.hasFDerivAt⟩, ?_⟩
  change ContDiffAt ℂ 0 (fderiv ℂ (fderiv ℂ u)) z
  rw [contDiffAt_zero]
  have : FiniteDimensional ℝ (E →L[ℂ] F) :=
    FiniteDimensional.of_injective (ContinuousLinearMap.restrictScalarsIsometry ℂ E F ℝ ℝ).toLinearMap
      (ContinuousLinearMap.restrictScalarsIsometry ℂ E F ℝ ℝ).injective
  exact contDiffAt_zero.mp (real_regularity (hD.fderiv_right (m := 0) (by simp)) hD')

end Regularity

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

/-- Real variation along a holomorphic field preserves multiplication
by a given complex scalar. The Lipschitz estimate here is for the
linearized equation on the indicated time interval. -/
theorem gradient_variation_map_smul (F : ℝ → V → V) (G : V → V)
    {z : V} {a b : ℝ} {K : ℝ≥0}
    (hF : ∀ t ∈ Ioo a b, ContDiffAt ℝ 2 (Function.uncurry F) (t, z))
    (hG : ∀ t ∈ Ioo a b, DifferentiableAt ℂ G (F t z))
    (hK : ∀ t ∈ Ioo a b, ‖fderiv ℂ G (F t z)‖ ≤ K)
    (hd : ∀ t ∈ Ioo a b, ∀ᶠ y in 𝓝 z, HasDerivAt (fun s ↦ F s y) (G (F t y)) t)
    (c : ℂ) (v : V) {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hi : fderiv ℝ (F s) z (c • v) = c • fderiv ℝ (F s) z v) :
    fderiv ℝ (F t) z (c • v) = c • fderiv ℝ (F t) z v := by
  let D (u : ℝ) := fderiv ℝ (F u) z
  let L (u : ℝ) := fderiv ℂ G (F u z)
  have hD (u : ℝ) (hu : u ∈ Ioo a b) (w : V) :
      HasDerivAt (fun r ↦ D r w) (L u (D u w)) u := by
    have h := hasDerivAt_flow_fderiv F G (hF u hu) ((hG u hu).restrictScalars ℝ) (hd u hu) w
    rw [(hG u hu).fderiv_restrictScalars ℝ] at h
    exact h
  refine ODE_solution_unique_of_mem_Ioo (v := fun u w ↦ L u w) (s := fun _ ↦ univ)
    (K := K) (f := fun r ↦ D r (c • v)) (g := fun r ↦ c • D r v)
    (fun u hu ↦ (ContinuousLinearMap.lipschitzWith_of_opNorm_le (hK u hu)).lipschitzOnWith)
    hs (fun u hu ↦ ⟨hD u hu _, mem_univ _⟩) (fun u hu ↦ ⟨?_, mem_univ _⟩) hi ht
  rw [map_smul]
  exact (hD u hu v).const_smul c

private theorem local_spatial_holomorphic (F : ℝ → V → V) (G : V → V) {z : V} {s : ℝ}
    (hF : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ 2 (Function.uncurry F) (t, z))
    (hG : ContDiffAt ℂ ω G (F s z))
    (hd : ∀ᶠ t in 𝓝 s, ∀ᶠ y in 𝓝 z, HasDerivAt (fun u ↦ F u y) (G (F t y)) t) :
    ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ (F s) z ↔ DifferentiableAt ℂ (F t) z := by
  have hc : ContinuousAt (fun t ↦ F t z) s := hd.self_of_nhds.self_of_nhds.continuousAt
  have hg : ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ G (F t z) :=
    (hc.eventually (hG.eventually (by simp))).mono fun _ h ↦ h.differentiableAt (by simp)
  let K : ℝ≥0 := ‖fderiv ℂ G (F s z)‖₊ + 1
  have hK : ∀ᶠ t in 𝓝 s, ‖fderiv ℂ G (F t z)‖ ≤ K := by
    have hc' : ContinuousAt (fun t ↦ ‖fderiv ℂ G (F t z)‖) s :=
      ((hG.fderiv_right (m := 0) (by simp)).continuousAt.comp (f := fun t ↦ F t z) hc).norm
    have hl : ‖fderiv ℂ G (F s z)‖ < K := by simp [K]
    exact (hc'.eventually (gt_mem_nhds hl)).mono fun _ h ↦ le_of_lt h
  obtain ⟨a, b, hs, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hF.and hg).and (hK.and hd))
  have htr {u v : ℝ} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b)
      (h : DifferentiableAt ℂ (F u) z) : DifferentiableAt ℂ (F v) z := by
    have hFr : DifferentiableAt ℝ (F v) z :=
      ((hsub hv).1.1.differentiableAt two_ne_zero).comp z
        (hasFDerivAt_prodMk_right v z).differentiableAt
    apply complex_of_smul hFr
    intro c w
    apply gradient_variation_map_smul F G (K := K) (fun _ h ↦ (hsub h).1.1)
      (fun _ h ↦ (hsub h).1.2) (fun _ h ↦ (hsub h).2.1) (fun _ h ↦ (hsub h).2.2)
      c w hu hv
    rw [h.fderiv_restrictScalars ℝ]
    exact map_smul (fderiv ℂ (F u) z) c w
  exact (isOpen_Ioo.eventually_mem hs).mono fun _ ht ↦ ⟨htr hs ht, htr ht hs⟩

namespace IsPositiveForm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}

private theorem change_output_chart {p : V → X} {z : V} (hc : ContinuousAt p z)
    (e q : Chart n X) (he : p z ∈ e.val.source) (hq : p z ∈ q.val.source)
    (hd : DifferentiableAt ℂ (e.val ∘ p) z) : DifferentiableAt ℂ (q.val ∘ p) z := by
  have hq' : e.val.symm (e.val (p z)) ∈ q.val.source := by rwa [e.val.left_inv he]
  have h := (chart_change_contDiffAt e q (e.val.map_source he) hq').differentiableAt (by simp)
  apply (h.comp z hd).congr_of_eventuallyEq
  filter_upwards [hc.eventually (e.val.open_source.eventually_mem he)] with y hy
  simp only [Function.comp_apply, e.val.left_inv hy]

variable (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯) (Φ : ℝ → X → X)
    (h₀ : ∀ x, Φ 0 x = x) (hΦ : ∀ t, Continuous (Φ t))
    (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z)
    (hd : ∀ (e q : Chart n X) z t, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
      ContDiffAt ℝ 2 (Function.uncurry (fun s ↦ q.val ∘ Φ s ∘ e.val.symm)) (t, z))

include h₀ hΦ hγ ha hd

/-- Holomorphicity of each spatial slice, with an arbitrary input
and output chart. The trajectory may leave either chart at other times. -/
theorem differentiableAt_gradient_flow (e q : Chart n X) {z : V} (t : ℝ)
    (hz : z ∈ e.val.target) (hq : Φ t (e.val.symm z) ∈ q.val.source) :
    DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z := by
  let x := e.val.symm z
  let P := {s : ℝ | ∀ g : Chart n X, Φ s x ∈ g.val.source →
    DifferentiableAt ℂ (g.val ∘ Φ s ∘ e.val.symm) z}
  have hc (s : ℝ) : ContinuousAt (Φ s ∘ e.val.symm) z :=
    (hΦ s).continuousAt.comp (e.val.continuousAt_symm hz)
  have hlocal (s : ℝ) : ∀ᶠ u in 𝓝 s, s ∈ P ↔ u ∈ P := by
    let g := achart V (Φ s x)
    let F := fun u ↦ g.val ∘ Φ u ∘ e.val.symm
    have hs : Φ s x ∈ g.val.source := mem_chart_source _ _
    have hnear : ∀ᶠ u in 𝓝 s, Φ u x ∈ g.val.source :=
      (hγ x s (mem_univ s)).1.eventually (g.val.open_source.eventually_mem hs)
    have hF : ∀ᶠ u in 𝓝 s, ContDiffAt ℝ 2 (Function.uncurry F) (u, z) :=
      hnear.mono fun u hu ↦ hd e g z u hz hu
    have hvel : ∀ᶠ u in 𝓝 s, ∀ᶠ y in 𝓝 z,
        HasDerivAt (fun v ↦ F v y) (hw.chartGradient f g (F u y)) u := by
      filter_upwards [hnear] with u hu
      filter_upwards [(hc u).eventually (g.val.open_source.eventually_mem hu)] with y hy
      exact (hγ (e.val.symm y) u (mem_univ u)).2 g hy
    have hiff (u : ℝ) (hu : Φ u x ∈ g.val.source) :
        u ∈ P ↔ DifferentiableAt ℂ (F u) z :=
      ⟨fun h ↦ h g hu, fun h r hr ↦ change_output_chart (hc u) g r hu hr h⟩
    have h := local_spatial_holomorphic F (hw.chartGradient f g) hF
      (ha g _ (g.val.map_source hs)) hvel
    filter_upwards [hnear, h] with u hu hsu
    exact (hiff s hs).trans (hsu.trans (hiff u hu).symm)
  have hcl : IsClopen P := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun u hu ↦ (hlocal u).mono fun _ h ↦ mt h.mpr hu
    · exact isOpen_iff_mem_nhds.mpr fun u hu ↦ (hlocal u).mono fun _ h ↦ h.mp hu
  have hzero : 0 ∈ P := by
    intro g hg
    rw [h₀] at hg
    rw [show Φ 0 = id from funext h₀, Function.id_comp]
    exact (chart_change_contDiffAt e g hz hg).differentiableAt (by simp)
  exact (show t ∈ P by rw [hcl.eq_univ ⟨0, hzero⟩]; exact mem_univ _) q hq

/-- The real joint C² hypothesis supplies the same order of complex
regularity of the spatial slices. -/
theorem contDiffAt_gradient_flow (e q : Chart n X) {z : V} (t : ℝ)
    (hz : z ∈ e.val.target) (hq : Φ t (e.val.symm z) ∈ q.val.source) :
    ContDiffAt ℂ 2 (q.val ∘ Φ t ∘ e.val.symm) z := by
  apply complex_regularity
  · exact (hd e q z t hz hq).comp z (contDiffAt_const.prodMk contDiffAt_id)
  have hc : ContinuousAt (Φ t ∘ e.val.symm) z :=
    (hΦ t).continuousAt.comp (e.val.continuousAt_symm hz)
  filter_upwards [e.val.open_target.eventually_mem hz,
    hc.eventually (q.val.open_source.eventually_mem hq)] with y hy hyq
  exact hw.differentiableAt_gradient_flow f Φ h₀ hΦ hγ ha hd e q t hy hyq

end IsPositiveForm
end LeanGeometry.Kahler
