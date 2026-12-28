module

public import LeanGeometry.Geometry.Kahler.FiberRegular
public import LeanGeometry.Geometry.Kahler.GlobalPotential
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Openness of the regular values of a proper projection

A single pair of charts suffices to test surjectivity of the differential
at a point. Surjectivity persists under small perturbations by testing
the composite with a fixed right inverse. Properness then turns this
pointwise open condition into an open condition on the full fiber.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Function Filter Set Topology
open scoped ContDiff Manifold

variable {n k d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
local notation "V(" m ")" => (Fin m → ℂ)
variable [ChartedSpace V(n) X] {π : X → Y} {p : Y → V(d)}

/-- Holomorphic projection in ambient coordinates implies holomorphic
projection in a chosen regular base chart. -/
theorem IsEmbeddedChartAt.contDiffAt_comp {g : OpenPartialHomeomorph Y V(k)}
    {u : V(n) → Y} {z : V(n)} (hg : IsEmbeddedChartAt p g (u z))
    (hu : ContinuousAt u z) (hd : ContDiffAt ℂ ω (p ∘ u) z) :
    ContDiffAt ℂ ω (g ∘ u) z := by
  obtain ⟨l, hl, he⟩ := hg.2.2
  exact (hl.comp z hd).congr_of_eventuallyEq (he.symm.comp_tendsto hu)

private theorem surjective_near {F : V(n) → V(k)} {a : V(n)}
    (h : ContDiffAt ℂ ω F a) (hs : Surjective (fderiv ℂ F a)) :
    ∀ᶠ z in 𝓝 a, Surjective (fderiv ℂ F z) := by
  obtain ⟨g, hg⟩ := (fderiv ℂ F a).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  let G := g.toContinuousLinearMap
  have hi : ((fderiv ℂ F a).comp G).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℂ _, ContinuousLinearMap.ext fun v ↦ (DFunLike.congr_fun hg v).symm⟩
  have hc : ContinuousAt (fun z ↦ (fderiv ℂ F z).comp G) a :=
    (h.fderiv_right (m := ω) (by simp)).continuousAt.clm_comp continuousAt_const
  filter_upwards [hc.eventually hi.eventually_nhds] with z hz
  obtain ⟨L, hL⟩ := hz
  intro v
  refine ⟨G (L.symm v), ?_⟩
  exact (DFunLike.congr_fun hL (L.symm v)).symm.trans (L.apply_symm_apply v)

variable [IsManifold 𝓘(ℂ, V(n)) ω X]

/-- One surjective coordinate differential implies surjectivity in
every pair of compatible charts at the same point. -/
theorem surjective_change_submersion_chart (hπ : Continuous π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((p ∘ π) ∘ e.val.symm) z)
    {x : X} (a : Chart n X) (ha : x ∈ a.val.source)
    {b : OpenPartialHomeomorph Y V(k)} (hb : IsEmbeddedChartAt p b (π x))
    (hs : Surjective (fderiv ℂ (b ∘ π ∘ a.val.symm) (a.val x)))
    (e : Chart n X) (he : x ∈ e.val.source)
    {g : OpenPartialHomeomorph Y V(k)} (hg : IsEmbeddedChartAt p g (π x)) :
    Surjective (fderiv ℂ (g ∘ π ∘ e.val.symm) (e.val x)) := by
  let R := b ∘ g.symm
  let Q := g ∘ π ∘ e.val.symm
  let P := e.val ∘ a.val.symm
  have hid : HasHolomorphicGerm p id (π x) := ⟨id, contDiffAt_id, EventuallyEq.rfl⟩
  have hR : DifferentiableAt ℂ R (g (π x)) :=
    (hid.contDiffAt_chart continuousAt_id hg hb).differentiableAt (by simp)
  have hP : DifferentiableAt ℂ P (a.val x) :=
    (chart_change_contDiffAt a e (a.val.map_source ha)
      (by rwa [a.val.left_inv ha])).differentiableAt (by simp)
  have hQ : DifferentiableAt ℂ Q (e.val x) := by
    have hg' : IsEmbeddedChartAt p g ((π ∘ e.val.symm) (e.val x)) := by
      rwa [comp_apply, e.val.left_inv he]
    exact hg'.differentiableAt_comp (hπ.continuousAt.comp (e.val.continuousAt_symm
      (e.val.map_source he))) ((hh e _ (e.val.map_source he)).differentiableAt (by simp))
  have hPx : P (a.val x) = e.val x := by simp only [P, comp_apply, a.val.left_inv ha]
  have hQx : Q (e.val x) = g (π x) := by simp only [Q, comp_apply, e.val.left_inv he]
  have hQ' : HasFDerivAt Q (fderiv ℂ Q (e.val x)) (P (a.val x)) := by
    rw [hPx]
    exact hQ.hasFDerivAt
  have hR' : HasFDerivAt R (fderiv ℂ R (g (π x))) ((Q ∘ P) (a.val x)) := by
    rw [comp_apply, hPx, hQx]
    exact hR.hasFDerivAt
  have hcomp : (b ∘ π ∘ a.val.symm) =ᶠ[𝓝 (a.val x)] R ∘ (Q ∘ P) := by
    have hc : Tendsto a.val.symm (𝓝 (a.val x)) (𝓝 x) := by
      simpa only [a.val.left_inv ha] using (a.val.continuousAt_symm (a.val.map_source ha)).tendsto
    filter_upwards [hc.eventually (e.val.open_source.eventually_mem he),
      hc.eventually (hπ.continuousAt.eventually (g.open_source.eventually_mem hg.1))] with z hz hz'
    simp only [R, Q, P, comp_apply, e.val.left_inv hz, g.left_inv hz']
  have hd := (hR'.comp _ (hQ'.comp _ hP.hasFDerivAt)).congr_of_eventuallyEq hcomp
  rw [hd.fderiv] at hs
  let L := fderiv ℂ R (g (π x))
  have hL : Surjective L := fun v ↦ by
    obtain ⟨w, hw⟩ := hs v
    exact ⟨fderiv ℂ Q (e.val x) (fderiv ℂ P (a.val x) w), hw⟩
  have hi : Injective L.toLinearMap := LinearMap.injective_iff_surjective.mpr hL
  intro v
  obtain ⟨w, hw⟩ := hs (L v)
  exact ⟨fderiv ℂ P (a.val x) w, hi hw⟩

/-- The locus of regular values is open for a proper holomorphic
projection into an embedded analytic space. -/
theorem isOpen_regularValues (hπ : IsProperMap π) (hp : Continuous p)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((p ∘ π) ∘ e.val.symm) z)
    (k : ℕ) : IsOpen (regularValues n k π p) := by
  let U : Set X := {x | ∃ (a : Chart n X) (b : OpenPartialHomeomorph Y V(k)),
    x ∈ a.val.source ∧ IsEmbeddedChartAt p b (π x) ∧
      Surjective (fderiv ℂ (b ∘ π ∘ a.val.symm) (a.val x))}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨a, b, ha, hb, hs⟩
    have hb' : IsEmbeddedChartAt p b ((π ∘ a.val.symm) (a.val x)) := by
      rwa [comp_apply, a.val.left_inv ha]
    have hd := hb'.contDiffAt_comp (hπ.continuous.continuousAt.comp
      (a.val.continuousAt_symm (a.val.map_source ha))) (hh a _ (a.val.map_source ha))
    filter_upwards [a.val.open_source.mem_nhds ha,
      hπ.continuous.continuousAt.eventually (hb.eventually hp),
      (a.val.continuousAt ha).eventually (surjective_near hd hs)] with z hz hz' hzs
    exact ⟨a, b, hz, hz', hzs⟩
  have heq : regularValues n k π p = regularBase p k ∩ (π '' Uᶜ)ᶜ := by
    ext y
    constructor
    · intro hy
      refine ⟨hy.1, ?_⟩
      rintro ⟨x, hx, rfl⟩
      obtain ⟨b, hb⟩ := hy.1
      let a := achart V(n) x
      have ha : x ∈ a.val.source := mem_chart_source _ _
      exact hx ⟨a, b, ha, hb, hy.2 b hb a _ (a.val.map_source ha) (by rw [a.val.left_inv ha])⟩
    · rintro ⟨hy, hc⟩
      refine ⟨hy, ?_⟩
      intro g hg e z hz hzy
      have hu : e.val.symm z ∈ U :=
        Classical.byContradiction fun h ↦ hc ⟨e.val.symm z, h, hzy⟩
      obtain ⟨a, b, ha, hb, hs⟩ := hu
      rw [← hzy] at hg
      have ht := surjective_change_submersion_chart hπ.continuous hh a ha hb hs e
        (e.val.map_target hz) hg
      rwa [e.val.right_inv hz] at ht
  rw [heq]
  exact (isOpen_regularBase hp k).inter (hπ.isClosedMap _ ho.isClosed_compl).isOpen_compl

end LeanGeometry.Kahler
