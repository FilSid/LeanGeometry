module

public import LeanGeometry.Geometry.Complex.ClosedForms
public import LeanGeometry.Geometry.Complex.HolomorphicSubmersion
public import LeanGeometry.Topology.ProperOpenFiber
import Mathlib.Analysis.Normed.Module.Convex

/-! # Fibers of proper holomorphic submersions

A holomorphic submersion has a neighborhood at each point where the
slices of every fiber are preconnected. In submersion coordinates they
are intersections of a ball with affine subspaces. When the target is a
complex vector space and the map is proper, the local-to-global principle
then gives preconnected fibers, including the fiber at zero.
-/

public section
namespace LeanGeometry.Kahler

open Function KAWA Metric Set
open scoped ContDiff Manifold

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuous tuple with squared coordinate norm proportional to a
proper potential is proper. In the normalization used here, the scale
may even vanish. -/
theorem isProperMap_of_proper_norm_sq {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    {Z : X → ι → E} {G : X → ℝ} {a : ℝ} (hG : IsProperMap G) (hZ : Continuous Z)
    (hn : ∀ x, 2 * G x = a * ∑ i, ‖Z x i‖ ^ 2) : IsProperMap Z := by
  let g := fun z : ι → E ↦ a * (∑ i, ‖z i‖ ^ 2) / 2
  have hg : Continuous g := by unfold g; fun_prop
  refine isProperMap_of_comp_of_t2 hZ hg ?_
  have he : g ∘ Z = G := by
    ext x
    change a * (∑ i, ‖Z x i‖ ^ 2) / 2 = G x
    rw [← hn, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rwa [he]

variable [ChartedSpace V(n) X] [IsManifold I(n) ω X]
    [ChartedSpace V(d) Y] [IsManifold I(d) ω Y]

/-- Near a single point of submersion, one neighborhood works for every
fiber. The base may be any complex manifold. -/
theorem exists_isOpen_preconnected_slices_of_holomorphic_submersion
    {Z : X → Y} {x : X} (hh : ContMDiffAt I(n) I(d) ω Z x)
    (hs : Surjective (mfderiv I(n) I(d) Z x)) :
    ∃ U, x ∈ U ∧ IsOpen U ∧ ∀ y, IsPreconnected (U ∩ Z ⁻¹' {y}) := by
  obtain ⟨h, U, e, g, -, hx, -, he, hg, -, -, hcoord⟩ :=
    holomorphic_submersion_coordinates_at hh hs
  subst U
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp e.open_target _ (e.map_source hx)
  let B := ball (e x) r
  let L := LinearMap.funLeft ℝ ℂ (Fin.castLE h)
  have hmem (u : V(n)) (hu : u ∈ B) : Z (e.symm u) ∈ g.source := by
    rw [hg]
    exact mem_image_of_mem Z (e.map_target (hB hu))
  have heq (u : V(n)) (hu : u ∈ B) : g (Z (e.symm u)) = L u := by
    funext i
    rw [hcoord _ (e.map_target (hB hu)), e.right_inv (hB hu)]
    rfl
  refine ⟨e.symm '' B, ⟨e x, mem_ball_self hr, e.left_inv hx⟩,
    e.symm.isOpen_image_of_subset_source isOpen_ball hB, fun y ↦ ?_⟩
  rcases eq_empty_or_nonempty (e.symm '' B ∩ Z ⁻¹' {y}) with hempty | ⟨_, ⟨u, hu, rfl⟩, hy⟩
  · rw [hempty]
    exact isPreconnected_empty
  have hgy : y ∈ g.source := (show Z (e.symm u) = y from hy) ▸ hmem u hu
  have heq' : e.symm '' B ∩ Z ⁻¹' {y} = e.symm '' (B ∩ L ⁻¹' {g y}) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨v, hv, rfl⟩, hvy⟩
      exact ⟨v, ⟨hv, (heq v hv).symm.trans (congrArg g hvy)⟩, rfl⟩
    · rintro _ ⟨v, ⟨hv, hvy⟩, rfl⟩
      exact ⟨⟨v, hv, rfl⟩, g.injOn (hmem v hv) hgy ((heq v hv).trans hvy)⟩
  rw [heq']
  have hc : Convex ℝ (B ∩ L ⁻¹' {g y}) :=
    (convex_ball _ _).inter ((convex_singleton _).linear_preimage L)
  exact hc.isPreconnected.image e.symm (e.continuousOn_symm.mono (inter_subset_left.trans hB))

/-- A proper holomorphic submersion with nonempty source and
preconnected target is surjective. -/
theorem surjective_of_proper_holomorphic_submersion [Nonempty X] [PreconnectedSpace Y]
    {Z : X → Y} (hZ : IsProperMap Z) (hh : ContMDiff I(n) I(d) ω Z)
    (hs : ∀ x, Surjective (mfderiv I(n) I(d) Z x)) : Surjective Z :=
  surjective_of_isClosedMap_isOpenMap hZ.isClosedMap (holomorphic_submersion_isOpenMap hh hs)

variable [T2Space X] [PreconnectedSpace X] {Z : X → V(d)}

/-- Proper holomorphic submersions to a complex vector space have
preconnected fibers if the total space is preconnected and Hausdorff. -/
theorem isPreconnected_fiber_of_holomorphic_submersion (hZ : IsProperMap Z)
    (hh : ContMDiff I(n) I(d) ω Z) (hs : ∀ x, Surjective (mfderiv I(n) I(d) Z x))
    (y : V(d)) : IsPreconnected (Z ⁻¹' {y}) :=
  isPreconnected_preimage_of_proper_open hZ (holomorphic_submersion_isOpenMap hh hs)
    (fun x ↦ exists_isOpen_preconnected_slices_of_holomorphic_submersion (hh x) (hs x))
    isPreconnected_singleton

/-- The fiber criterion using the given complex charts and ordinary
complex Fréchet derivatives, with no metric or flow data. -/
theorem isPreconnected_fiber_of_chart_submersion (hZ : IsProperMap Z)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Surjective (fderiv ℂ (Z ∘ e.val.symm) z)) (y : V(d)) :
    IsPreconnected (Z ⁻¹' {y}) := by
  have hm : ContMDiff I(n) I(d) ω Z := by
    intro x
    rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ,
      contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
    exact hh (achart V(n) x) _ ((achart V(n) x).val.map_source (mem_chart_source _ _))
  refine isPreconnected_fiber_of_holomorphic_submersion hZ hm (fun x ↦ ?_) y
  rw [mfderiv, ite_eq_left ((hm x).mdifferentiableAt (by simp)), ModelWithCorners.range_eq_univ,
    fderivWithin_univ]
  exact hs (achart V(n) x) _ ((achart V(n) x).val.map_source (mem_chart_source _ _))

end LeanGeometry.Kahler
