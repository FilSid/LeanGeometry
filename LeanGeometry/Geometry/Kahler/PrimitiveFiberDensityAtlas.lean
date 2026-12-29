module

public import LeanGeometry.Geometry.Kahler.PrimitiveFiberDensity

/-! # Submersion fiber volume from its adapted atlas -/

public section
namespace KAWA

open Set Function IsManifold
open scoped ContDiff Manifold Topology
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace V(n) X] [ChartedSpace V(m) Y]
  {f : X → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}
  [ChartedSpace V(d) {p // f p = y}]

/-- A fiber atlas made from adapted charts admits corresponding ambient chart choices. -/
theorem exists_adapted_fiber_chart_choice
    (z : {p // f p = y} → OpenPartialHomeomorph X V(n))
    (u : {p // f p = y} → OpenPartialHomeomorph {p // f p = y} V(d))
    (hu : atlas V(d) {p // f p = y} = range u)
    (hz : ∀ x, IsFiberSlice f y P (z x) (u x)) :
    ∃ A : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n),
      ∀ e, IsFiberSlice f y P (A e) e.val := by
  classical
  have h (e : Chart d {p // f p = y}) : ∃ x, u x = e.val := by
    exact (Set.ext_iff.mp hu e.val).mp e.property
  choose x hx using h
  refine ⟨fun e ↦ z (x e), ?_⟩
  intro e
  rw [← hx e]
  exact hz (x e)

/-- A submersion admits one splitting and one family of ambient adapted
charts for all fibers, each carrying its induced positive volume. -/
theorem exists_submersion_fiber_volume [IsManifold I(n) ω X] [IsManifold I(m) ω Y]
    [Nonempty X] (Ω : PositiveVolume n X) (hf : ContMDiff I(n) I(m) ω f)
    (hs : ∀ x, Surjective (mfderiv I(n) I(m) f x)) :
    ∃ (P : V(n) ≃L[ℂ] (V(m) × V(n - m)))
      (z : X → OpenPartialHomeomorph X V(n)),
      (∀ x, x ∈ (z x).source ∧ z x ∈ maximalAtlas I(n) ω X ∧
        ∀ p ∈ (z x).source, f p ∈ (chartAt V(m) (f x)).source ∧
          (P (z x p)).1 = chartAt V(m) (f x) (f p)) ∧
      ∀ y : Y,
        ∃ u : {p // f p = y} → OpenPartialHomeomorph {p // f p = y} V(n - m),
          (∀ x, x ∈ (u x).source ∧ IsFiberSlice f y P (z x.val) (u x)) ∧
          ∃ c : ChartedSpace V(n - m) {p // f p = y},
            letI := c
            IsManifold I(n - m) ω {p // f p = y} ∧
            (∀ x, chartAt V(n - m) x = u x) ∧
            atlas V(n - m) {p // f p = y} = range u ∧
            ∃ Ωf : PositiveVolume (n - m) {p // f p = y},
              ∀ (e : Chart (n - m) {p // f p = y}) (x : {p // f p = y})
                (v : V(n - m)), e.val = u x → v ∈ e.val.target →
                  Ωf.density e v = Ω.atlasDensity (z x.val) (e.val.symm v).val := by
  classical
  obtain ⟨P,hP⟩ := submersion_charts hf hs
  choose z hzx hz hq using hP
  refine ⟨P,z,fun x ↦ ⟨hzx x,hz x,hq x⟩,?_⟩
  intro y
  have hslices (x : {p // f p = y}) :
      ∃ u : OpenPartialHomeomorph {p // f p = y} V(n - m),
        x ∈ u.source ∧ IsFiberSlice f y P (z x.val) u := by
    apply exists_fiber_slice_of_chart x (hzx x.val) (hz x.val)
    simpa only [x.property] using hq x.val
  choose u hu hslice using hslices
  let c : ChartedSpace V(n - m) {p // f p = y} :=
    { atlas := range u
      chartAt := u
      mem_chart_source := hu
      chart_mem_atlas := fun x ↦ mem_range_self x }
  let _ : ChartedSpace V(n - m) {p // f p = y} := c
  have hman : IsManifold I(n - m) ω {p // f p = y} := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩ v hv
    exact (fiber_slice_analytic (hslice p) (hslice q) hv.1.1 hv.1.2).contDiffWithinAt
  obtain ⟨A,hA⟩ := exists_adapted_fiber_chart_choice (fun x ↦ z x.val) u rfl hslice
  refine ⟨u,fun x ↦ ⟨hu x,hslice x⟩,c,hman,fun _ ↦ rfl,rfl,inducedFiberVolume Ω A hA,?_⟩
  intro e x v he hv
  apply inducedFiberVolume_density_eq Ω A hA e hv
  rw [he]
  exact hslice x

end KAWA
