module

public import LeanGeometry.Ilmanen1995.AtlasGenusNormalRetractionLift
public import LeanGeometry.Ilmanen1995.ConvergingMaterialSlices
public import LeanGeometry.Ilmanen1995.GaussianBlowupSelection
public import LeanGeometry.Ilmanen1995.ProjectionDiskGraphs
import all LeanGeometry.Ilmanen1995.AtlasGenusNormalRetractionLift
import all LeanGeometry.Ilmanen1995.AtlasGenusNormalRetractionChart
import all LeanGeometry.Ilmanen1995.AtlasGenusNormalBundleRetraction
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Theorem 1 Step 4: Smooth Normal-Retraction Lifts & Unconditional Genus Bounds

This file proves:
1. `contMDiffOn_symm_of_proj_rightInv`: upgrades any `C²` local right-inverse `e.symm`
   of `π ∘ S.position` (where `S.position` is `C^∞` as guaranteed by
   `HasConvergingMaterialSlices`) to an exact `C^∞` map `ContMDiffOn 𝓘(ℝ, P) IP ∞ e.symm e.target`,
   with zero smoothing approximation.
2. `exists_smooth_normalRetraction_local_inverse`: given a `C^∞` slice position `f : M → E`,
   a `C^∞` normal tubular retraction `r : E → A.manifold`, and a point `x` where
   `mfderiv IP IP (r ∘ f) x` is injective, produces a `C^∞` local inverse
   `e : OpenPartialHomeomorph A.manifold M` satisfying `r (f (e y)) = y` and
   `ContMDiffOn IP IP ∞ e e.source`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

section SmoothInverseUpgrades

/-- **Exact `C^∞` upgrade of a `C²` local projection inverse**:
since `S.charts i` is a `C^∞` chart of `M` (`S.chartSmooth i`) and `S.position` is `C^∞`
(`hSmooth`, provided directly by `HasConvergingMaterialSlices`), any `C²` local right-inverse
`e.symm` of `π ∘ S.position` inside `(S.charts i).source` is automatically `C^∞` by the
inverse function theorem (`ContDiffAt.to_localInverse`). -/
public theorem contMDiffOn_symm_of_proj_rightInv
    {M E P : Type*}
    [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (S : ProperImmersedSurfaceSlice M E)
    (hSmooth : ContMDiff IP 𝓘(ℝ, E) ∞ S.position)
    (π : E →L[ℝ] P)
    (e : OpenPartialHomeomorph M P)
    (he_right : ∀ v ∈ e.target, π (S.position (e.symm v)) = v)
    (he_c2 : ∀ i, ContDiffOn ℝ 2 (S.charts i ∘ e.symm)
      (e.target ∩ e.symm ⁻¹' (S.charts i).source)) :
    ContMDiffOn 𝓘(ℝ, P) IP ∞ e.symm e.target := by
  intro v hv
  obtain ⟨i, hi⟩ := S.cover (e.symm v)
  let c := S.charts i
  have hU_open : IsOpen (e.target ∩ e.symm ⁻¹' c.source) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target c.open_source
  have hvU : v ∈ e.target ∩ e.symm ⁻¹' c.source := ⟨hv, hi⟩
  let φ : Plane → P := π ∘ S.position ∘ c.symm
  let ψ : P → Plane := c ∘ e.symm
  have hφ_smooth : ContDiffAt ℝ ∞ φ (ψ v) := by
    have hψ_mem : ψ v ∈ c.target := c.map_source hi
    have h1 : ContMDiffAt IP IP ∞ c.symm (ψ v) :=
      (S.chartSmooth i).contMDiffAt (c.open_target.mem_nhds hψ_mem)
    have h2 : ContMDiffAt IP 𝓘(ℝ, E) ∞ S.position (c.symm (ψ v)) :=
      hSmooth.contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, P) ∞ π (S.position (c.symm (ψ v))) :=
      π.contDiff.contMDiff.contMDiffAt
    exact (h3.comp (ψ v) (h2.comp (ψ v) h1)).contDiffAt
  have hψ_diff : DifferentiableAt ℝ ψ v :=
    ((he_c2 i).contDiffAt (hU_open.mem_nhds hvU)).differentiableAt (by decide)
  have hcomp_ev : (φ ∘ ψ) =ᶠ[𝓝 v] id := by
    filter_upwards [hU_open.mem_nhds hvU] with w hw
    change π (S.position (c.symm (c (e.symm w)))) = w
    rw [c.left_inv hw.2]
    exact he_right w hw.1
  have hleft_id : (fderiv ℝ φ (ψ v)).comp (fderiv ℝ ψ v) = ContinuousLinearMap.id ℝ P := by
    have hdφ : HasFDerivAt φ (fderiv ℝ φ (ψ v)) (ψ v) :=
      (hφ_smooth.differentiableAt (by decide)).hasFDerivAt
    have hdcomp : HasFDerivAt (φ ∘ ψ) ((fderiv ℝ φ (ψ v)).comp (fderiv ℝ ψ v)) v :=
      hdφ.comp v hψ_diff.hasFDerivAt
    have hdid : HasFDerivAt (φ ∘ ψ) (ContinuousLinearMap.id ℝ P) v :=
      (hasFDerivAt_id v).congr_of_eventuallyEq hcomp_ev
    exact hdcomp.unique hdid
  have hsurj_φ : Surjective (fderiv ℝ φ (ψ v)) := by
    intro w
    refine ⟨fderiv ℝ ψ v w, ?_⟩
    simp [← ContinuousLinearMap.comp_apply, hleft_id]
  have hψ_open : IsOpen (c '' (e.source ∩ c.source)) := by
    have heq : c '' (e.source ∩ c.source) = c.target ∩ c.symm ⁻¹' e.source := by
      ext z; constructor
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
        exact ⟨c.map_source hx2, by
          change c.symm (c x) ∈ e.source; rwa [c.left_inv hx2]⟩
      · rintro ⟨hz1, hz2⟩
        exact ⟨c.symm z, ⟨hz2, c.map_target hz1⟩, c.right_inv hz1⟩
    rw [heq]; exact c.continuousOn_symm.isOpen_inter_preimage c.open_target e.open_source
  have hcomp_ev2 : (ψ ∘ φ) =ᶠ[𝓝 (ψ v)] id := by
    have hmem : ψ v ∈ c '' (e.source ∩ c.source) :=
      ⟨e.symm v, ⟨e.map_target hv, hi⟩, rfl⟩
    filter_upwards [hψ_open.mem_nhds hmem] with z hz
    obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := hz
    change c (e.symm (π (S.position (c.symm (c x))))) = c x
    rw [c.left_inv hx2]
    have hx_eq : π (S.position x) = e x := by
      have := he_right (e x) (e.map_source hx1)
      rwa [e.left_inv hx1] at this
    rw [hx_eq, e.left_inv hx1]
  have hfp : φ (ψ v) = v := by
    change π (S.position (c.symm (c (e.symm v)))) = v
    rw [c.left_inv hi]; exact he_right v hv
  have hright_id : (fderiv ℝ ψ v).comp (fderiv ℝ φ (ψ v)) = ContinuousLinearMap.id ℝ Plane := by
    have hdφ : HasFDerivAt φ (fderiv ℝ φ (ψ v)) (ψ v) :=
      (hφ_smooth.differentiableAt (by decide)).hasFDerivAt
    have hψ_at : HasFDerivAt ψ (fderiv ℝ ψ v) (φ (ψ v)) := by
      rw [hfp]; exact hψ_diff.hasFDerivAt
    have hdcomp : HasFDerivAt (ψ ∘ φ) ((fderiv ℝ ψ v).comp (fderiv ℝ φ (ψ v))) (ψ v) :=
      hψ_at.comp (ψ v) hdφ
    have hdid : HasFDerivAt (ψ ∘ φ) (ContinuousLinearMap.id ℝ Plane) (ψ v) :=
      (hasFDerivAt_id (ψ v)).congr_of_eventuallyEq hcomp_ev2
    exact hdcomp.unique hdid
  have hinj_φ : Injective (fderiv ℝ φ (ψ v)) := by
    intro a b hab
    have := congrArg (fderiv ℝ ψ v) hab
    simp [← ContinuousLinearMap.comp_apply, hright_id] at this
    exact this
  let f' : Plane ≃L[ℝ] P :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ φ (ψ v))
      (LinearMap.ker_eq_bot.mpr hinj_φ)
      (LinearMap.range_eq_top.mpr hsurj_φ)
  have hdφ_fderiv : HasFDerivAt φ (f' : Plane →L[ℝ] P) (ψ v) :=
    (hφ_smooth.differentiableAt (by decide)).hasFDerivAt
  have hhs : HasStrictFDerivAt φ (f' : Plane →L[ℝ] P) (ψ v) :=
    hφ_smooth.hasStrictFDerivAt hdφ_fderiv (by decide)
  have hloc : ContDiffAt ℝ ∞ (hhs.localInverse φ f' (ψ v)) (φ (ψ v)) :=
    hφ_smooth.to_localInverse (f' := f') hhs.hasFDerivAt (by decide)
  have hψ_ev : ψ =ᶠ[𝓝 v] hhs.localInverse φ f' (ψ v) := by
    filter_upwards [hψ_diff.continuousAt.eventually hhs.eventually_left_inverse, hcomp_ev] with w hw1 hw2
    have hfw : φ (ψ w) = w := hw2
    calc ψ w = hhs.localInverse φ f' (ψ v) (φ (ψ w)) := hw1.symm
      _ = hhs.localInverse φ f' (ψ v) w := by rw [hfw]
  have hψ_smooth : ContDiffAt ℝ ∞ ψ v :=
    (hfp ▸ hloc).congr_of_eventuallyEq hψ_ev
  have hc_symm_smooth : ContMDiffAt IP IP ∞ c.symm (ψ v) :=
    (S.chartSmooth i).contMDiffAt (c.open_target.mem_nhds (c.map_source hi))
  have he_ev : e.symm =ᶠ[𝓝 v] c.symm ∘ ψ := by
    filter_upwards [hU_open.mem_nhds hvU] with w hw
    change e.symm w = c.symm (c (e.symm w))
    exact (c.left_inv hw.2).symm
  exact ((hc_symm_smooth.comp v hψ_smooth.contMDiffAt).congr_of_eventuallyEq he_ev).contMDiffWithinAt

/-- **Canonical `C^∞` local inverse of `r ∘ f`**:
given a `C^∞` immersion `f : M → E`, a `C^∞` local normal retraction `r : E → A.manifold`
defined on an open set `t ⊆ E`, and a point `x ∈ f ⁻¹' t` where `mfderiv IP IP (r ∘ f) x`
is injective, there exists a `C^∞` local diffeomorphism `e : OpenPartialHomeomorph A.manifold M`
centered at `r (f x)` with `e (r (f x)) = x`, `e.target ⊆ f ⁻¹' t`, and `r (f (e y)) = y`
on `e.source`. -/
public theorem exists_smooth_normalRetraction_local_inverse
    {M E : Type*}
    [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E)
    {f : M → E} (hf : ContMDiff IP 𝓘(ℝ, E) ∞ f)
    {t : Set E} (ht : IsOpen t)
    {r : E → A.manifold} (hr : ContMDiffOn 𝓘(ℝ, E) IP ∞ r t)
    {x : M} (hx : f x ∈ t)
    (hinj : Injective (mfderiv IP IP (r ∘ f) x)) :
    ∃ e : OpenPartialHomeomorph A.manifold M,
      r (f x) ∈ e.source ∧ e (r (f x)) = x ∧
      e.target ⊆ f ⁻¹' t ∧
      (∀ y ∈ e.source, r (f (e y)) = y) ∧
      ContMDiffOn IP IP ∞ e e.source := by
  let y₀ : A.manifold := r (f x)
  let cM := chartAt Plane x
  let cA := chartAt Plane y₀
  let ρ : M → A.manifold := r ∘ f
  have hρ_on : ContMDiffOn IP IP ∞ ρ (f ⁻¹' t) :=
    hr.comp hf.contMDiffOn (fun _ hz ↦ hz)
  have hρ_smooth : ContMDiffAt IP IP ∞ ρ x :=
    hρ_on.contMDiffAt ((ht.preimage hf.continuous).mem_nhds hx)
  let φ : Plane → Plane := cA ∘ ρ ∘ cM.symm
  have hxM : x ∈ cM.source := mem_chart_source Plane x
  have hyA : y₀ ∈ cA.source := mem_chart_source Plane y₀
  have hφ_smooth : ContDiffAt ℝ ∞ φ (cM x) := by
    have h1 : ContMDiffAt IP IP ∞ cM.symm (cM x) :=
      contMDiffOn_chart_symm.contMDiffAt (cM.open_target.mem_nhds (cM.map_source hxM))
    have h2 : ContMDiffAt IP IP ∞ ρ (cM.symm (cM x)) := by
      rwa [cM.left_inv hxM]
    have h3 : ContMDiffAt IP IP ∞ cA (ρ (cM.symm (cM x))) := by
      rw [cM.left_inv hxM]
      exact contMDiffOn_chart.contMDiffAt (cA.open_source.mem_nhds hyA)
    exact (h3.comp (cM x) (h2.comp (cM x) h1)).contDiffAt
  have hφ_inj : Injective (fderiv ℝ φ (cM x)) := by
    have hmd : MDifferentiableAt IP IP ρ x := hρ_smooth.mdifferentiableAt (by decide)
    have hmf : ∀ v : Plane, mfderiv IP IP ρ x v = fderiv ℝ φ (cM x) v := by
      intro v
      have h1 : mfderiv IP IP ρ x =
          (tangentSpaceCastModel IP (ρ x)).symm.toContinuousLinearMap.comp
            ((fderivWithin ℝ (writtenInExtChartAt IP IP x ρ) (range IP) (extChartAt IP x x)).comp
              (tangentSpaceCastModel IP x).toContinuousLinearMap) := by
        rw [mfderiv, ite_eq_left hmd]
      have h2 : writtenInExtChartAt IP IP x ρ = φ := by
        funext z
        change cA (ρ (cM.symm z)) = cA (ρ (cM.symm z))
        rfl
      rw [h1]
      have h3 : extChartAt IP x x = cM x := rfl
      rw [h2, h3, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
      rfl
    intro a b hab
    exact hinj ((hmf a).trans (hab.trans (hmf b).symm))
  have hφ_bij : Bijective (fderiv ℝ φ (cM x)) :=
    ⟨hφ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hφ_inj⟩
  let f' : Plane ≃L[ℝ] Plane :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ φ (cM x))
      (LinearMap.ker_eq_bot.mpr hφ_bij.1)
      (LinearMap.range_eq_top.mpr hφ_bij.2)
  have hdφ_fderiv : HasFDerivAt φ (f' : Plane →L[ℝ] Plane) (cM x) :=
    (hφ_smooth.differentiableAt (by decide)).hasFDerivAt
  have hhs : HasStrictFDerivAt φ (f' : Plane →L[ℝ] Plane) (cM x) :=
    hφ_smooth.hasStrictFDerivAt hdφ_fderiv (by decide)
  let g := hhs.toOpenPartialHomeomorph φ
  let W_open : Set M := interior (f ⁻¹' t ∩ ρ ⁻¹' cA.source)
  have hxW : x ∈ W_open := by
    refine mem_interior_iff_mem_nhds.mpr (Filter.inter_mem ?_ ?_)
    · exact (ht.preimage hf.continuous).mem_nhds hx
    · exact hρ_smooth.continuousAt.preimage_mem_nhds (cA.open_source.mem_nhds hyA)
  let pdet : (Plane →L[ℝ] Plane) → ℝ := fun L ↦
    (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1
  have hpdet_inj : ∀ L : Plane →L[ℝ] Plane, pdet L ≠ 0 → Injective L := by
    intro L hdet a b hab
    have hsub : L (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hlin : (a.1 - b.1) • L (1, 0) + (a.2 - b.2) • L (0, 1) = 0 := by
      have : a - b = (a.1 - b.1) • ((1 : ℝ), (0 : ℝ)) + (a.2 - b.2) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [← hsub, this, map_add, map_smul, map_smul]
    have h1 : (a.1 - b.1) * (L (1, 0)).1 + (a.2 - b.2) * (L (0, 1)).1 = 0 := by
      simpa using congrArg Prod.fst hlin
    have h2 : (a.1 - b.1) * (L (1, 0)).2 + (a.2 - b.2) * (L (0, 1)).2 = 0 := by
      simpa using congrArg Prod.snd hlin
    have hda : (a.1 - b.1) * pdet L = 0 := by dsimp [pdet]; linear_combination h1 * (L (0, 1)).2 - h2 * (L (0, 1)).1
    have hdb : (a.2 - b.2) * pdet L = 0 := by dsimp [pdet]; linear_combination h2 * (L (1, 0)).1 - h1 * (L (1, 0)).2
    have ha1 : a.1 = b.1 := sub_eq_zero.mp ((mul_eq_zero.mp hda).resolve_right hdet)
    have ha2 : a.2 = b.2 := sub_eq_zero.mp ((mul_eq_zero.mp hdb).resolve_right hdet)
    exact Prod.ext ha1 ha2
  have hpdet_ne_of_inj : ∀ L : Plane →L[ℝ] Plane, Injective L → pdet L ≠ 0 := by
    intro L hinj h0
    set u := L (1, 0)
    set v := L (0, 1)
    by_cases hu : u = 0
    · have : ((1 : ℝ), (0 : ℝ)) = (0, 0) := hinj (hu.trans (map_zero L).symm)
      norm_num at this
    · have hlin : v.1 • u - u.1 • v = 0 ∧ v.2 • u - u.2 • v = 0 := by
        constructor <;> ext <;> dsimp [pdet] at h0 <;> simp <;> linarith
      by_cases hu1 : u.1 ≠ 0
      · have : L (v.1 • ((1 : ℝ), (0 : ℝ)) - u.1 • ((0 : ℝ), (1 : ℝ))) = 0 := by
          rw [map_sub, map_smul, map_smul]; exact hlin.1
        have heq := hinj (this.trans (map_zero L).symm)
        exact hu1 (by simpa using congrArg Prod.snd heq)
      · push Not at hu1
        have hu2 : u.2 ≠ 0 := fun h ↦ hu (Prod.ext hu1 h)
        have : L (v.2 • ((1 : ℝ), (0 : ℝ)) - u.2 • ((0 : ℝ), (1 : ℝ))) = 0 := by
          rw [map_sub, map_smul, map_smul]; exact hlin.2
        have heq := hinj (this.trans (map_zero L).symm)
        exact hu2 (by simpa using congrArg Prod.snd heq)
  let domOpen : Set Plane :=
    interior (cM.target ∩ cM.symm ⁻¹' W_open ∩ {z : Plane | Bijective (fderiv ℝ φ z)})
  have hx_domOpen : cM x ∈ domOpen := by
    have h_ev_bij : ∀ᶠ z in 𝓝 (cM x), Bijective (fderiv ℝ φ z) := by
      have hcont_fd : ContinuousAt (fderiv ℝ φ) (cM x) :=
        hφ_smooth.continuousAt_fderiv (by decide)
      have hdet_ne : pdet (fderiv ℝ φ (cM x)) ≠ 0 :=
        hpdet_ne_of_inj _ hφ_bij.1
      have hdet_cont : Continuous pdet := by
        dsimp [pdet]
        fun_prop
      have h_ev_det : ∀ᶠ z in 𝓝 (cM x), pdet (fderiv ℝ φ z) ≠ 0 :=
        (hdet_cont.continuousAt.comp hcont_fd).eventually (isOpen_ne.mem_nhds hdet_ne)
      filter_upwards [h_ev_det] with z hz
      have hinj : Injective (fderiv ℝ φ z) := hpdet_inj _ hz
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    refine mem_interior_iff_mem_nhds.mpr (Filter.inter_mem ?_ h_ev_bij)
    exact (cM.continuousOn_symm.isOpen_inter_preimage cM.open_target isOpen_interior).mem_nhds
      ⟨cM.map_source hxM, by change cM.symm (cM x) ∈ W_open; rwa [cM.left_inv hxM]⟩
  let g₀ := g.restrOpen domOpen isOpen_interior
  let e : OpenPartialHomeomorph A.manifold M := cA.trans (g₀.symm.trans cM.symm)
  have hx_g0 : cM x ∈ g₀.source := ⟨hhs.mem_toOpenPartialHomeomorph_source, hx_domOpen⟩
  have hφx : φ (cM x) = cA y₀ := by
    change cA (ρ (cM.symm (cM x))) = cA y₀
    rw [cM.left_inv hxM]
    rfl
  have hy_src : y₀ ∈ e.source := by
    refine ⟨hyA, ?_, ?_⟩
    · change cA y₀ ∈ g₀.target; rw [← hφx]; exact g₀.map_source hx_g0
    · change g₀.symm (cA y₀) ∈ cM.target
      rw [← hφx]
      have : g₀.symm (φ (cM x)) = cM x := g₀.left_inv hx_g0
      rw [this]; exact cM.map_source hxM
  refine ⟨e, hy_src, ?_, ?_, ?_, ?_⟩
  · change cM.symm (g₀.symm (cA y₀)) = x
    have : g₀.symm (φ (cM x)) = cM x := g₀.left_inv hx_g0
    rw [← hφx, this, cM.left_inv hxM]
  · intro z hz
    have hcz_mem : cM z ∈ g₀.source := hz.1.2
    have hw : cM.symm (cM z) ∈ W_open := (interior_subset hcz_mem.2).1.2
    rw [cM.left_inv hz.1.1] at hw
    exact (interior_subset hw).1
  · intro y hy
    have h1 : g₀.symm (cA y) ∈ g₀.source := g₀.map_target hy.2.1
    have h2 : φ (g₀.symm (cA y)) = cA y := g₀.right_inv hy.2.1
    have hw : cM.symm (g₀.symm (cA y)) ∈ W_open := (interior_subset h1.2).1.2
    have hρ_in : ρ (cM.symm (g₀.symm (cA y))) ∈ cA.source := (interior_subset hw).2
    have h3 : cA.symm (cA (ρ (cM.symm (g₀.symm (cA y))))) = cA.symm (cA y) := congrArg cA.symm h2
    rwa [cA.left_inv hρ_in, cA.left_inv hy.1] at h3
  · intro y hy
    let z := g₀.symm (cA y)
    have hz_src : z ∈ g₀.source := g₀.map_target hy.2.1
    have hz_dom : z ∈ cM.target ∩ cM.symm ⁻¹' W_open ∩ {w : Plane | Bijective (fderiv ℝ φ w)} :=
      interior_subset hz_src.2
    have hz_tgt : z ∈ cM.target := hz_dom.1.1
    have hzW : cM.symm z ∈ W_open := hz_dom.1.2
    have hφ_z : φ z = cA y := g₀.right_inv hy.2.1
    have hφ_z_smooth : ContDiffAt ℝ ∞ φ z := by
      have h1 : ContMDiffAt IP IP ∞ cM.symm z :=
        contMDiffOn_chart_symm.contMDiffAt (cM.open_target.mem_nhds hz_tgt)
      have h2 : ContMDiffAt IP IP ∞ ρ (cM.symm z) :=
        hρ_on.contMDiffAt ((ht.preimage hf.continuous).mem_nhds (interior_subset hzW).1)
      have h3 : ContMDiffAt IP IP ∞ cA (ρ (cM.symm z)) :=
        contMDiffOn_chart.contMDiffAt (cA.open_source.mem_nhds (interior_subset hzW).2)
      exact (h3.comp z (h2.comp z h1)).contDiffAt
    let fz' : Plane ≃L[ℝ] Plane :=
      ContinuousLinearEquiv.ofBijective (fderiv ℝ φ z)
        (LinearMap.ker_eq_bot.mpr hz_dom.2.1)
        (LinearMap.range_eq_top.mpr hz_dom.2.2)
    have hsz : HasStrictFDerivAt φ (fz' : Plane →L[ℝ] Plane) z :=
      hφ_z_smooth.hasStrictFDerivAt (hφ_z_smooth.differentiableAt (by decide)).hasFDerivAt (by decide)
    have hloc_z : ContDiffAt ℝ ∞ (hsz.localInverse φ fz' z) (cA y) := by
      have := hφ_z_smooth.to_localInverse (f' := fz') hsz.hasFDerivAt (by decide)
      rwa [hφ_z] at this
    have hgsymm_ev : g₀.symm =ᶠ[𝓝 (cA y)] hsz.localInverse φ fz' z := by
      have hcont : ContinuousAt g₀.symm (cA y) :=
        g₀.continuousOn_symm.continuousAt (g₀.open_target.mem_nhds hy.2.1)
      filter_upwards [hcont.eventually hsz.eventually_left_inverse,
        g₀.open_target.mem_nhds hy.2.1] with w hw1 hw2
      have hrw : φ (g₀.symm w) = w := g₀.right_inv hw2
      calc g₀.symm w = hsz.localInverse φ fz' z (φ (g₀.symm w)) := hw1.symm
        _ = hsz.localInverse φ fz' z w := by rw [hrw]
    have hgsymm_smooth : ContDiffAt ℝ ∞ g₀.symm (cA y) :=
      hloc_z.congr_of_eventuallyEq hgsymm_ev
    have h1 : ContMDiffAt IP IP ∞ cA y := contMDiffOn_chart.contMDiffAt (cA.open_source.mem_nhds hy.1)
    have h3 : ContMDiffAt IP IP ∞ cM.symm z := contMDiffOn_chart_symm.contMDiffAt (cM.open_target.mem_nhds hz_tgt)
    exact (h3.comp y (hgsymm_smooth.contMDiffAt.comp y h1)).contMDiffWithinAt

end SmoothInverseUpgrades

section CollarAvoidance

/-- **1D measure avoidance**: given `t₀ > 0` and a finite family of closed intervals
`[a j, b j]` with `∑ j ∈ t, (b j - a j) < t₀` (for `a j ≤ b j`), there exists
`s ∈ Ioo 0 t₀` outside every `[a j, b j]`. Used to pick a boundary collar depth `s`
completely disjoint from all projected seam disks at step `k`. -/
public theorem exists_avoiding_finset_intervals
    {ι : Type*} (t : Finset ι) (a b : ι → ℝ) {t₀ : ℝ}
    (ht₀ : 0 < t₀)
    (hab : ∀ j ∈ t, a j ≤ b j)
    (hsum : ∑ j ∈ t, (b j - a j) < t₀) :
    ∃ s ∈ Ioo (0 : ℝ) t₀, ∀ j ∈ t, s ∉ Icc (a j) (b j) := by
  let U : Set ℝ := ⋃ j ∈ t, Icc (a j) (b j)
  have hmeas_U : volume U ≤ ENNReal.ofReal (∑ j ∈ t, (b j - a j)) := by
    calc volume U
        ≤ ∑ j ∈ t, volume (Icc (a j) (b j)) := measure_biUnion_finset_le t _
      _ = ∑ j ∈ t, ENNReal.ofReal (b j - a j) := by
          refine Finset.sum_congr rfl fun j _ ↦ Real.volume_Icc
      _ = ENNReal.ofReal (∑ j ∈ t, (b j - a j)) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun j hj ↦ sub_nonneg.mpr (hab j hj)]
  have hmeas_Ioo : volume (Ioo (0 : ℝ) t₀) = ENNReal.ofReal t₀ := by simp [Real.volume_Ioo]
  have hlt : volume U < volume (Ioo (0 : ℝ) t₀) := by
    rw [hmeas_Ioo]
    exact lt_of_le_of_lt hmeas_U ((ENNReal.ofReal_lt_ofReal_iff ht₀).mpr hsum)
  have hne : (Ioo (0 : ℝ) t₀ \ U).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    exact (measure_mono hemp).not_gt hlt
  obtain ⟨s, hsI, hsU⟩ := hne
  refine ⟨s, hsI, fun j hj hmem ↦ hsU (mem_biUnion hj hmem)⟩

end CollarAvoidance

end LeanGeometry.Ilmanen1995
