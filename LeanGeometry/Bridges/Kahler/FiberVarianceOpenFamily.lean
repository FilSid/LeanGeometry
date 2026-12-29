module

public import LeanGeometry.Bridges.Kahler.FiberVarianceOpenFamilyGeometry
public import LeanGeometry.Geometry.Kahler.PrimitiveFiberDensityAtlas

/-! # A common adapted atlas for the fibers of a regular projection -/

public section
namespace LeanGeometry.Kahler

open KAWA Set Function IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)

variable {n d m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X] {π : X → Y} {p : Y → V(m)}

/-- Over a regular coordinate domain one linear splitting and one family
of ambient adapted charts give compatible atlases for all fibers. -/
theorem exists_regular_open_fiber_family (hπ : IsProperMap π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((p ∘ π) ∘ e.val.symm) z)
    (hC : ∀ y ∈ regularValues n d π p, IsPreconnected (π ⁻¹' {y}))
    (g : OpenPartialHomeomorph Y V(d)) (B : Opens E(d)) (U : Opens X) [Nonempty U]
    (hB : ∀ y ∈ B, let v := (euclideanModelEquiv d).symm y
      v ∈ g.target ∧ g.symm v ∈ regularValues n d π p ∧ IsEmbeddedChartAt p g (g.symm v))
    (hU : ∀ x, x ∈ U ↔ π x ∈ g.source ∧ euclideanModelEquiv d (g (π x)) ∈ B)
    (Ω : PositiveVolume n U) :
    let q := fun x : U ↦ g (π x.val)
    let F (y : E(d)) := {x : U // q x = (euclideanModelEquiv d).symm y}
    Continuous q ∧ (∀ x, euclideanModelEquiv d (q x) ∈ B) ∧
      ∃ (P : V(n) ≃L[ℂ] (V(d) × V(n - d))) (z : U → OpenPartialHomeomorph U V(n))
        (c : ∀ y, ChartedSpace V(n - d) (F y))
        (A : ∀ y, letI := c y
          Chart (n - d) (F y) → OpenPartialHomeomorph U V(n)),
        (∀ x, x ∈ (z x).source ∧ z x ∈ maximalAtlas I(n) ω U ∧
          ∀ v ∈ (z x).source, (P (z x v)).1 = q v) ∧
        ∀ y, letI := c y
          IsManifold I(n - d) ω (F y) ∧ CompactSpace (F y) ∧ PreconnectedSpace (F y) ∧
            (∀ x : F y, IsFiberSlice q ((euclideanModelEquiv d).symm y) P
              (z x.val) (chartAt V(n - d) x)) ∧
            (atlas V(n - d) (F y)) = Set.range (chartAt V(n - d)) ∧
            ∀ e, IsFiberSlice q ((euclideanModelEquiv d).symm y) P (A y e) e.val := by
  classical
  intro q F
  obtain ⟨hq, hr, hqB, htop⟩ := regular_open_fiber_geometry hπ hh hC g B U hB hU
  obtain ⟨P, z, hz, hfam⟩ := exists_submersion_fiber_volume Ω hq hr
  have hbase (x : U) : x ∈ (z x).source ∧ z x ∈ maximalAtlas I(n) ω U ∧
      ∀ v ∈ (z x).source, (P (z x v)).1 = q v := by
    obtain ⟨hx, hm, hp⟩ := hz x
    refine ⟨hx, hm, fun v hv ↦ ?_⟩
    change (P (z x v)).1 = g (π v.val)
    simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq] using (hp v hv).2
  have hfiber (y : E(d)) :
      ∃ c : ChartedSpace V(n - d) (F y), letI := c
        ∃ A : Chart (n - d) (F y) → OpenPartialHomeomorph U V(n),
          IsManifold I(n - d) ω (F y) ∧ CompactSpace (F y) ∧ PreconnectedSpace (F y) ∧
            (∀ x : F y, IsFiberSlice q ((euclideanModelEquiv d).symm y) P
              (z x.val) (chartAt V(n - d) x)) ∧
            (atlas V(n - d) (F y)) = Set.range (chartAt V(n - d)) ∧
            ∀ e, IsFiberSlice q ((euclideanModelEquiv d).symm y) P (A e) e.val := by
    obtain ⟨u, hu, c, hm, hchart, hatlas, _⟩ := hfam ((euclideanModelEquiv d).symm y)
    let _ : ChartedSpace V(n - d) (F y) := c
    obtain ⟨A, hA⟩ := exists_adapted_fiber_chart_choice (f := q) (P := P)
      (fun x : F y ↦ z x.val) u hatlas (fun x ↦ (hu x).2)
    have hcharts : (chartAt V(n - d) : F y → OpenPartialHomeomorph (F y) V(n - d)) = u :=
      funext hchart
    refine ⟨c, A, hm, (htop y).1, (htop y).2, ?_, ?_, hA⟩
    · intro x
      rw [hchart x]
      exact (hu x).2
    · rw [hcharts]
      exact hatlas
  choose c A hc using hfiber
  exact ⟨hq.continuous, hqB, P, z, c, A, hbase, hc⟩

end LeanGeometry.Kahler
