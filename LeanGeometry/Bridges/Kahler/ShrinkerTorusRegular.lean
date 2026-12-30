module

public import LeanGeometry.Bridges.Kahler.ShrinkerMomentQuadraticKernel
public import LeanGeometry.Geometry.Kahler.ConeGradient
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import LeanGeometry.Bridges.Kahler.RotatedGradientPairing
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # The regular directions of the torus moment map

At a point fixed by an isotropy subgroup, the complex span of every
orbit velocity is fixed by its tangent action. In particular the gradient
of each component of the moment map is fixed. This detects precisely
the infinitesimal stabilizer, also after passing to any equivariant
Darboux chart and separating the zero weights.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter IsManifold Multiplicative
open scoped Manifold ContDiff Topology

attribute [local instance] KAWA.real_smooth_manifold

variable {n k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
    {G : Type*} [TopologicalSpace G] [Group G] [MulAction G X] [ContinuousSMul G X]
local notation "V" => (Fin n → ℂ)
local notation "M" => 𝓘(ℂ, V)
local notation "J" => 𝓘(ℝ, V)
local notation "L" => (Fin k → ℝ)

variable (e : G ≃ₜ* (Fin k → Circle))
    (hh : ∀ g : G, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun x : X ↦ g • x))

omit [T2Space X] [TopologicalSpace G] [ContinuousSMul G X] in
include hh in
private theorem smul_chart_derivative {p : X} {g : G} (hg : g • p = p) :
    let q := achart V p
    let F := q.val ∘ (fun x : X ↦ g • x) ∘ q.val.symm
    DifferentiableAt ℂ F (q.val p) ∧
      ∀ v : V, (mfderiv J J (fun x : X ↦ g • x) p v : V) =
        fderiv ℂ F (q.val p) v := by
  intro q F
  have hp : p ∈ q.val.source := mem_chart_source _ _
  have hd : DifferentiableAt ℂ F (q.val p) :=
    (contDiffAt_comp_charts (hh g) q q (q.val.map_source hp)
      (by rw [q.val.left_inv hp, hg]; exact hp)).differentiableAt (by simp)
  have hs : ContMDiffAt J J ∞ (fun x : X ↦ g • x) p := by
    obtain ⟨hc, h⟩ := contMDiffAt_iff.mp (hh g p)
    exact contMDiffAt_iff.mpr ⟨hc, (h.of_le (m := ∞) (by simp)).restrict_scalars ℝ⟩
  refine ⟨hd, fun v ↦ ?_⟩
  rw [(hs.mdifferentiableAt (by simp)).mfderiv_abuse,
    ModelWithCorners.range_eq_univ, fderivWithin_univ]
  change fderiv ℝ (chartAt V (g • p) ∘ (fun x : X ↦ g • x) ∘ q.val.symm) (q.val p) v = _
  rw [hg]
  erw [hd.fderiv_restrictScalars ℝ]
  rfl

include hh in
/-- Every torus element fixing the point fixes each complex multiple of
each orbit velocity in the tangent representation. -/
theorem mfderiv_smul_torusGenerator {p : X} {g : G} (hg : g • p = p) (ξ : L) (b : ℂ) :
    let v := b • torusGenerator e (achart V p) (chartAt V p p) ξ
    (mfderiv J J (fun x : X ↦ g • x) p v : V) = v := by
  let q := achart V p
  let Φ := torusFlow X e ξ
  let F := q.val ∘ (fun x : X ↦ g • x) ∘ q.val.symm
  have hp : p ∈ q.val.source := mem_chart_source _ _
  have hc : Continuous (fun s ↦ Φ s p) := Φ.continuous continuous_id continuous_const
  have h0 : Φ 0 p ∈ q.val.source := by rw [Φ.map_zero_apply]; exact hp
  have hv := (torusGenerator_spec e hh ξ).2.2 p 0 q h0
  rw [Flow.map_zero_apply] at hv
  obtain ⟨hd, he⟩ := smul_chart_derivative hh hg
  have hD : DifferentiableAt ℂ F (q.val (Φ 0 p)) := by rw [Φ.map_zero_apply]; exact hd
  have h := (hD.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hv
  have heq : (fun t ↦ q.val (Φ t p)) =ᶠ[𝓝 (0 : ℝ)] F ∘ fun t ↦ q.val (Φ t p) := by
    filter_upwards [hc.continuousAt.eventually (q.val.open_source.eventually_mem h0)] with t ht
    simp only [Function.comp_apply, F, q.val.left_inv ht]
    have hcomm (a : G) : g * a = a * g :=
      e.injective (by rw [map_mul, map_mul, mul_comm])
    rw [torusFlow_apply, ← mul_smul, hcomm, mul_smul, hg]
  rw [Φ.map_zero_apply] at h
  have hV := (h.congr_of_eventuallyEq heq).unique hv
  dsimp only
  rw [he, map_smul]
  exact congrArg (b • ·) hV

variable [IsTopologicalGroup G] {w : ↥(closedForms n X)}

include hh in
/-- Testing a component of the moment map on the fixed tangent space
detects whether its velocity vanishes. The gradient itself is a fixed
vector, since it is minus the complex rotation of the velocity. -/
theorem IsPositiveForm.torus_moment_mem_of_fixed (hw : IsPositiveForm w)
    (μ : X → L →L[ℝ] ℝ) (hμ : ContMDiff J 𝓘(ℝ, L →L[ℝ] ℝ) ∞ μ)
    (hm : ∀ ξ : L, ∃ u : C^∞⟮J, X; ℝ⟯, (∀ x, μ x ξ = u x) ∧
      ∀ (q : Chart n X) z, z ∈ q.val.target →
        torusGenerator e q z ξ = Complex.I • hw.chartGradient u q z)
    (p : X) (H : Submodule ℝ L)
    (hH : ∀ ξ, ξ ∈ H ↔ torusGenerator e (achart V p) (chartAt V p p) ξ = 0)
    (ξ : L) (h : ∀ v : V, (∀ g : torusIsotropy e H,
      (mfderiv J J (fun x : X ↦ g • x) p v : V) = v) →
      fderiv ℝ (μ ∘ (chartAt V p).symm) (chartAt V p p) v ξ = 0) :
    ξ ∈ H := by
  let q := achart V p
  have hp : p ∈ q.val.source := mem_chart_source _ _
  have hz := q.val.map_source hp
  have hfix := torusIsotropy.smul_eq_self e H hh q hp (fun η ↦ (hH _).mp η.property)
  obtain ⟨u, hu, hv⟩ := hm ξ
  have hd := h (hw.chartGradient u q (q.val p)) (fun g ↦ by
    have h' := mfderiv_smul_torusGenerator e hh (g := g.val) (hfix g) ξ (-Complex.I)
    change (mfderiv J J (fun x : X ↦ g.val • x) p
      (-Complex.I • torusGenerator e q (q.val p) ξ) : V) =
      -Complex.I • torusGenerator e q (q.val p) ξ at h'
    rw [hv q _ hz, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h'
    exact h')
  have hF : DifferentiableAt ℝ (μ ∘ q.val.symm) (q.val p) :=
    (contMDiffAt_iff_contDiffAt.mp ((hμ _).comp _
      (contMDiffAt_symm_of_mem_maximalAtlas (subset_maximalAtlas q.property) hz))).differentiableAt
      (by simp)
  let E := ContinuousLinearMap.apply ℝ ℝ ξ
  have hE := E.hasFDerivAt.comp (q.val p) hF.hasFDerivAt
  have he : E ∘ μ ∘ q.val.symm = u ∘ q.val.symm := funext fun _ ↦ hu _
  rw [he] at hE
  have hzero : hw.chartGradient u q (q.val p) = 0 := by
    by_contra hne
    apply (hw q _ hz _ hne).ne'
    rw [hw.chartGradient_pairing u q hz, hE.fderiv]
    exact hd
  apply (hH ξ).mpr
  change torusGenerator e q (q.val p) ξ = 0
  rw [hv q _ hz, hzero, smul_zero]

omit [T2Space X] [IsTopologicalGroup G] [TopologicalSpace G] [ContinuousSMul G X] in
include hh in
private theorem fixed_chart_derivative {p : X} {g : G} (hg : g • p = p)
    (c : PartialDiffeomorph J J X V ∞) (hc : p ∈ c.source)
    (he : ∀ x ∈ c.source, c (g • x) = mfderiv J J (fun x : X ↦ g • x) p (c x))
    {v : V} (hv : (mfderiv J J (fun x : X ↦ g • x) p v : V) = v) :
    let w := fderiv ℝ (c ∘ (chartAt V p).symm) (chartAt V p p) v
    (mfderiv J J (fun x : X ↦ g • x) p w : V) = w := by
  let q := achart V p
  let z := q.val p
  let F := q.val ∘ (fun x : X ↦ g • x) ∘ q.val.symm
  let D : V →L[ℝ] V := mfderiv J J (fun x : X ↦ g • x) p
  let B := c ∘ q.val.symm
  have hp : p ∈ q.val.source := mem_chart_source _ _
  have hz : z ∈ q.val.target := q.val.map_source hp
  have hq : q.val.symm z = p := q.val.left_inv hp
  have hf : F z = z := by simp only [F, Function.comp_apply, hq, hg, z]
  obtain ⟨hd, hD⟩ := smul_chart_derivative hh hg
  have hF : HasFDerivAt F D z := by
    have hd' : DifferentiableAt ℂ F z := hd
    have hD' : D = (fderiv ℂ F z).restrictScalars ℝ := ContinuousLinearMap.ext hD
    rw [hD']
    exact hd'.hasFDerivAt.restrictScalars ℝ
  have hB : DifferentiableAt ℝ B z := by
    have hx : q.val.symm z ∈ c.source := hq.symm ▸ hc
    exact (contMDiffAt_iff_contDiffAt.mp
      (((c.contMDiffOn _ hx).contMDiffAt (c.open_source.mem_nhds hx)).comp _
        (contMDiffAt_symm_of_mem_maximalAtlas (subset_maximalAtlas q.property) hz))).differentiableAt
          (by simp)
  have heq : D ∘ B =ᶠ[𝓝 z] B ∘ F := by
    have hu := q.val.continuousAt_symm hz
    have ha : ContinuousAt (fun y ↦ g • q.val.symm y) z := (hh g).continuous.continuousAt.comp hu
    filter_upwards [hu.eventually (c.open_source.eventually_mem (show q.val.symm z ∈ c.source by
      rwa [hq])), ha.eventually (q.val.open_source.eventually_mem
        (show g • q.val.symm z ∈ q.val.source by rwa [hq, hg]))] with y hy hy'
    simp only [B, F, Function.comp_apply, q.val.left_inv hy', he _ hy]
    rfl
  have hb : HasFDerivAt B (fderiv ℝ B z) (F z) := by rw [hf]; exact hB.hasFDerivAt
  have h := (D.hasFDerivAt.comp z hB.hasFDerivAt).unique
    ((hb.comp z hF).congr_of_eventuallyEq heq)
  change D (fderiv ℝ B z v) = fderiv ℝ B z v
  exact (DFunLike.congr_fun h v).trans (congrArg (fderiv ℝ B z) hv)

/-- In equivariant coordinates split according to the common kernel of
the linearized action, the differential along the first factor has
annihilator contained in the infinitesimal stabilizer. The chart need
not have identity derivative at its center. -/
theorem IsPositiveForm.torus_moment_regular (hw : IsPositiveForm w)
    (μ : X → L →L[ℝ] ℝ) (hμ : ContMDiff J 𝓘(ℝ, L →L[ℝ] ℝ) ∞ μ)
    (hm : ∀ ξ : L, ∃ u : C^∞⟮J, X; ℝ⟯, (∀ x, μ x ξ = u x) ∧
      ∀ (q : Chart n X) z, z ∈ q.val.target →
        torusGenerator e q z ξ = Complex.I • hw.chartGradient u q z)
    (p : X) (H : Submodule ℝ L)
    (hH : ∀ ξ, ξ ∈ H ↔ torusGenerator e (achart V p) (chartAt V p p) ξ = 0)
    (c : PartialDiffeomorph J J X V ∞) (hc : p ∈ c.source) (hc0 : c p = 0)
    (heq : ∀ g : torusIsotropy e H, ∀ x ∈ c.source, g • x ∈ c.source ∧
      c (g • x) = mfderiv J J (fun x : X ↦ g • x) p (c x))
    {a d : ℕ} (T : V ≃L[ℝ] ((Fin a → ℂ) × (Fin d → ℂ)))
    (hT : ∀ v, (T v).2 = 0 ↔ ∀ ξ : H, torusLinearization e hh p H ξ v = 0) :
    ContDiffAt ℝ ∞ (μ ∘ c.symm ∘ T.symm) 0 ∧
      ∀ ξ : L, (∀ y : Fin a → ℂ, fderiv ℝ (μ ∘ c.symm ∘ T.symm) 0 (y, 0) ξ = 0) →
        ξ ∈ H := by
  let q := achart V p
  let z := q.val p
  have hp : p ∈ q.val.source := mem_chart_source _ _
  have hz : z ∈ q.val.target := q.val.map_source hp
  have hq : q.val.symm z = p := q.val.left_inv hp
  let F := μ ∘ c.symm ∘ T.symm
  have hF : ContDiffAt ℝ ∞ F 0 := by
    have h0 : T.symm 0 ∈ c.symm.source := by
      rw [map_zero, ← hc0]
      exact c.toOpenPartialHomeomorph.map_source hc
    exact contMDiffAt_iff_contDiffAt.mp ((hμ _).comp _
      (((c.symm.contMDiffOn _ h0).contMDiffAt (c.symm.open_source.mem_nhds h0)).comp _
        T.symm.contDiff.contMDiff.contMDiffAt))
  refine ⟨hF, fun ξ hξ ↦ hw.torus_moment_mem_of_fixed e hh μ hμ hm p H hH ξ ?_⟩
  intro v hv
  let B := c ∘ q.val.symm
  have hx : q.val.symm z ∈ c.source := hq.symm ▸ hc
  have hB : DifferentiableAt ℝ B z :=
    (contMDiffAt_iff_contDiffAt.mp
      (((c.contMDiffOn _ hx).contMDiffAt (c.open_source.mem_nhds hx)).comp _
        (contMDiffAt_symm_of_mem_maximalAtlas (subset_maximalAtlas q.property) hz))).differentiableAt
          (by simp)
  let u := fderiv ℝ B z v
  have hzero (η : H) : torusGenerator e (achart V p) (chartAt V p p) η.val = 0 :=
    (hH _).mp η.property
  have hfix := torusIsotropy.smul_eq_self e H hh q hp hzero
  have hu : (T u).2 = 0 := by
    apply (hT u).mpr
    apply (torusLinearization_eq_zero_iff e hh p H hzero u).mpr
    intro g
    exact fixed_chart_derivative hh (g := g.val) (hfix g) c hc
      (fun x hx ↦ (heq g x hx).2) (hv g)
  have hcomp : μ ∘ q.val.symm =ᶠ[𝓝 z] F ∘ T ∘ B := by
    filter_upwards [(q.val.continuousAt_symm hz).eventually (c.open_source.eventually_mem hx)]
      with y hy
    simp only [F, B, Function.comp_apply, T.symm_apply_apply]
    exact congrArg μ (c.toOpenPartialHomeomorph.left_inv hy).symm
  have h0 : (T ∘ B) z = 0 := by rw [Function.comp_apply, show B z = 0 from
    (congrArg c hq).trans hc0, map_zero]
  have hD : HasFDerivAt F (fderiv ℝ F 0) ((T ∘ B) z) := by
    rw [h0]
    exact (hF.differentiableAt (by simp)).hasFDerivAt
  have he := (hD.comp z (T.hasFDerivAt.comp z hB.hasFDerivAt)).congr_of_eventuallyEq hcomp
  change fderiv ℝ (μ ∘ q.val.symm) z v ξ = 0
  rw [he.fderiv]
  change fderiv ℝ F 0 (T u) ξ = 0
  rw [show T u = ((T u).1, 0) from Prod.ext rfl hu]
  exact hξ _

end LeanGeometry.Kahler
