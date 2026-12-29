module

public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import LeanGeometry.Geometry.Kahler.FiberRegular
import LeanGeometry.Geometry.Kahler.PrimitiveFiberMetric
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Geometry.Manifold.Submersion.Basic

/-! # Holomorphic descent along submersions with compact connected fibers

For Xu–Zhang §2, prove the analytic direct-image property over arbitrary open sets.
The maximum principle applies on the actual fibers, and local holomorphic sections
give regularity downstairs. For an affine space base, apply this to the projection
after each time map to obtain a unique holomorphic flow without assuming equivariance.
The argument concerns complex manifolds and does not construct an algebraic fibration.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Function Filter Set Topology IsManifold
open scoped ContDiff Manifold

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem contMDiffAt_of_differentiableAt_charts [CompleteSpace E]
    {S : Set X} (hS : IsOpen S) {h : X → E}
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ S →
      DifferentiableAt ℂ (h ∘ e.val.symm) z) {x : X} (hx : x ∈ S) :
    ContMDiffAt I(n) 𝓘(ℂ, E) ω h x := by
  let e := achart V(n) x
  have he : x ∈ e.val.source := mem_chart_source _ _
  have ht := e.val.map_source he
  have ho : IsOpen (e.val.target ∩ e.val.symm ⁻¹' S) :=
    e.val.continuousOn_symm.isOpen_inter_preimage e.val.open_target hS
  have hd : DifferentiableOn ℂ (h ∘ e.val.symm) (e.val.target ∩ e.val.symm ⁻¹' S) :=
    fun z hz ↦ (hh e z hz.1 hz.2).differentiableWithinAt
  have ha : ContDiffAt ℂ ω (h ∘ e.val.symm) (e.val x) :=
    (hd.analyticAt_of_finiteDimensional (ho.mem_nhds ⟨ht, by
      rwa [mem_preimage, e.val.left_inv he]⟩)).contDiffAt
  have hg := contMDiffAt_of_mem_maximalAtlas
    (subset_maximalAtlas (I := I(n)) (n := ω) e.property) he
  apply ((contMDiffAt_iff_contDiffAt.mpr ha).comp x hg).congr_of_eventuallyEq
  filter_upwards [e.val.open_source.eventually_mem he] with p hp
  simp only [comp_apply, e.val.left_inv hp]

section Submersion

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace V(d) Y]
    [IsManifold I(d) ω Y] {π : X → Y}

private theorem eq_of_compact_connected_fiber (hπ : ContMDiff I(n) I(d) ω π)
    (hs : ∀ x, Surjective (mfderiv I(n) I(d) π x)) {y : Y}
    (hc : IsCompact (π ⁻¹' {y})) (hk : IsConnected (π ⁻¹' {y}))
    {h : X → E} (hh : ∀ x, π x = y → MDifferentiableAt I(n) 𝓘(ℂ, E) h x)
    {x x' : X} (hx : π x = y) (hx' : π x' = y) : h x = h x' := by
  let F := {p // π p = y}
  let : CompactSpace F := isCompact_iff_compactSpace.mp hc
  let : ConnectedSpace F := isConnected_iff_connectedSpace.mp hk
  obtain ⟨P, z, u, hu, c, hm, hchart, -⟩ := submersion_fiber_atlas hπ hs ⟨x, hx⟩
  let := c
  let := hm
  have hd : MDifferentiable I(n - d) 𝓘(ℂ, E) (h ∘ (Subtype.val : F → X)) := by
    intro p
    apply (hh p.val p.property).comp p
    let e := achart V(n) p.val
    have he : p.val ∈ e.val.source := mem_chart_source _ _
    have hp := (hu p).1
    have hp' : ((u p).symm (u p p)).val ∈ e.val.source := by rwa [(u p).left_inv hp]
    have ha : ContMDiffAt I(n - d) I(n) ω (Subtype.val : F → X) p := by
      have hb : u p ∈ maximalAtlas I(n - d) ω F := hchart p ▸ chart_mem_maximalAtlas p
      rw [contMDiffAt_iff_of_mem_maximalAtlas hb (subset_maximalAtlas e.property) hp he]
      exact ⟨continuous_subtype_val.continuousAt,
        (fiber_inclusion_chart (z p) (u p) (hu p).2 e
          ((u p).map_source hp) hp').1.contDiffWithinAt⟩
    exact ha.mdifferentiableAt (by simp)
  exact hd.apply_eq_of_compactSpace ⟨x, hx⟩ ⟨x', hx'⟩

/-- Analytic direct image over an open subset of a complex manifold. Holomorphic
functions with values in a complex Banach space, in particular scalar functions,
descend uniquely on the open set. Only the fibers there need be compact and connected.
Uniqueness on the open set holds among all factorizations. -/
theorem exists_contMDiffOn_factor_of_holomorphic_submersion [CompleteSpace E]
    (hπ : ContMDiff I(n) I(d) ω π) (hs : ∀ x, Surjective (mfderiv I(n) I(d) π x))
    {U : Set Y} (hU : IsOpen U)
    (hf : ∀ y ∈ U, IsCompact (π ⁻¹' {y}) ∧ IsConnected (π ⁻¹' {y}))
    {h : X → E} (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → π (e.val.symm z) ∈ U →
      DifferentiableAt ℂ (h ∘ e.val.symm) z) :
    ∃ H : Y → E, ContMDiffOn I(d) 𝓘(ℂ, E) ω H U ∧ EqOn h (H ∘ π) (π ⁻¹' U) ∧
      ∀ G : Y → E, EqOn h (G ∘ π) (π ⁻¹' U) → EqOn G H U := by
  have hV := hU.preimage hπ.continuous
  have ha := fun x (hx : x ∈ π ⁻¹' U) ↦ contMDiffAt_of_differentiableAt_charts hV hh hx
  have ho : SurjOn π (π ⁻¹' U) U := by
    intro y hy
    obtain ⟨x, rfl⟩ := preimage_singleton_nonempty.mp (hf y hy).2.nonempty
    exact ⟨x, hy, rfl⟩
  have ht : FactorsThrough (h ∘ (Subtype.val : (π ⁻¹' U) → X)) (π ∘ Subtype.val) := by
    intro x x' he
    obtain ⟨hc, hk⟩ := hf _ x'.property
    apply eq_of_compact_connected_fiber hπ hs hc hk _ he rfl
    intro p hp
    exact (ha p (show π p ∈ U by rw [hp]; exact x'.property)).mdifferentiableAt (by simp)
  obtain ⟨H, hH⟩ := (factorsThrough_iff _).mp ht
  have he : EqOn h (H ∘ π) (π ⁻¹' U) := fun x hx ↦ congrFun hH ⟨x, hx⟩
  refine ⟨H, ?_, he, fun G hG ↦ (hG.symm.trans he).cancel_right ho⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := ho hy
  have hsub := (holomorphic_submersion_of_surjective_mfderiv hπ hs x).isSubmersionAt
  apply ContMDiffAt.contMDiffWithinAt
  apply (hsub.contMDiffAt_comp_iff le_rfl).mp
  exact (ha x hx).congr_of_eventuallyEq (he.symm.eventuallyEq_of_mem (hV.mem_nhds hx))

end Submersion

variable {π : X → V(d)}

/-- Local sections detect analytic germs of functions on affine space from their
pullbacks. This implication requires no compactness or connectedness of fibers. -/
theorem hasAnalyticDescent_of_holomorphic_submersion (hπ : ContMDiff I(n) I(d) ω π)
    (hs : ∀ x, Surjective (mfderiv I(n) I(d) π x)) (ho : Surjective π) :
    HasAnalyticDescent n π id := by
  intro U hU h _ hh y hy
  obtain ⟨x, rfl⟩ := ho y
  refine ⟨h, contMDiffAt_iff_contDiffAt.mp ?_, EventuallyEq.rfl⟩
  have hsub := (holomorphic_submersion_of_surjective_mfderiv hπ hs x).isSubmersionAt
  apply (hsub.contMDiffAt_comp_iff le_rfl).mp
  exact contMDiffAt_of_differentiableAt_charts (hU.preimage hπ.continuous) hh hy

/-- Every holomorphic real flow descends uniquely along a holomorphic submersion
onto affine space with compact connected fibers. No equivariance is assumed.
The same flow has holomorphic time maps and preserves the regular values. -/
theorem existsUnique_descended_analytic_flow_of_submersion (hπ : ContMDiff I(n) I(d) ω π)
    (hs : ∀ x, Surjective (mfderiv I(n) I(d) π x))
    (hf : ∀ y, IsCompact (π ⁻¹' {y}) ∧ IsConnected (π ⁻¹' {y}))
    (Φ : Flow ℝ X)
    (hΦ : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source → DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z) :
    ∃! Ψ : Flow ℝ V(d), (∀ t x, π (Φ t x) = Ψ t (π x)) ∧
      (∀ t y, HasHolomorphicGerm id (Ψ t) y) ∧ ∀ k, IsInvariant Ψ (regularValues n k π id) := by
  have ho : Surjective π := fun y ↦ preimage_singleton_nonempty.mp (hf y).2.nonempty
  have hq := (holomorphic_submersion_isOpenMap hπ hs).isQuotientMap hπ.continuous ho
  have hh (e : Chart n X) z (hz : z ∈ e.val.target) :
      DifferentiableAt ℂ ((id ∘ π) ∘ e.val.symm) z := by
    have he := subset_maximalAtlas (I := I(n)) (n := ω) e.property
    exact (contMDiffAt_iff_contDiffAt.mp ((hπ _).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas he hz))).differentiableAt (by simp)
  have hconst (t : ℝ) (x y : X) (hxy : π x = π y) : π (Φ t x) = π (Φ t y) := by
    have ht (e : Chart n X) z (hz : z ∈ e.val.target) (_ : π (e.val.symm z) ∈ univ) :
        DifferentiableAt ℂ ((π ∘ Φ t) ∘ e.val.symm) z :=
      differentiableAt_comp_chart hh ((Φ.continuous_toFun t).continuousAt.comp
        (e.val.continuousAt_symm hz)) (fun q hq ↦ hΦ t e q z hz hq)
    obtain ⟨H, -, he, -⟩ := exists_contMDiffOn_factor_of_holomorphic_submersion hπ hs
      isOpen_univ (fun y _ ↦ hf y) ht
    exact (he (show x ∈ π ⁻¹' univ from mem_univ _)).trans
      ((congrArg H hxy).trans (he (show y ∈ π ⁻¹' univ from mem_univ _)).symm)
  obtain ⟨Ψ, he, hu⟩ := existsUnique_quotient_flow Φ hq hconst
  have hdesc := hasAnalyticDescent_of_holomorphic_submersion hπ hs ho
  have hhol := hdesc.hasHolomorphicGerm_of_flow continuous_id hh hΦ he
  exact ⟨Ψ, ⟨he, hhol, regularValues_invariant hπ.continuous hh hΦ he hhol⟩,
    fun P hP ↦ hu P hP.1⟩

end LeanGeometry.Kahler
