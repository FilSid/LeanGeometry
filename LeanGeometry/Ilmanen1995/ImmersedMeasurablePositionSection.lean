module

public import LeanGeometry.Ilmanen1995.ProperImmersionLocalSheets
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! # A measurable selection of a material preimage -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function MeasureTheory Set TopologicalSpace

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [SecondCountableTopology M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The closed position image has a Borel right inverse into the actual
material surface. Overlapping immersed sheets are resolved by taking the
first projected-coordinate chart in a countable cover. -/
public theorem exists_measurable_position_section (S : ProperImmersedSurfaceSlice M E) :
    ∃ σ : range S.position → M, Measurable σ ∧ ∀ y, S.position (σ y) = y := by
  classical
  rcases isEmpty_or_nonempty M with hEmpty | hNonempty
  · have : IsEmpty (range S.position) :=
      ⟨fun ⟨_,x,_⟩ ↦ isEmptyElim x⟩
    refine ⟨isEmptyElim,fun B _ ↦ ?_,fun y ↦ isEmptyElim y⟩
    convert MeasurableSet.empty using 1
    ext y
    exact isEmptyElim y
  choose i L e hex hSub hProj hEmb using S.exists_local_projection_sheet
  let U (x : M) := (e x).source
  have hU : (⋃ x, U x) = univ := eq_univ_of_forall (fun x ↦ mem_iUnion.mpr ⟨x,hex x⟩)
  obtain ⟨T,hT,hCov⟩ := isOpen_iUnion_countable U (fun x ↦ (e x).open_source)
  rw [hU] at hCov
  have hTne : T.Nonempty := by
    obtain ⟨x⟩ := hNonempty
    have hx : x ∈ ⋃ t ∈ T, U t := hCov.symm ▸ mem_univ x
    obtain ⟨t,ht⟩ := mem_iUnion.mp hx
    exact ⟨t,(mem_iUnion.mp ht).1⟩
  obtain ⟨b,hb⟩ := hT.exists_eq_range hTne
  have hB : (⋃ n : ℕ, U (b n)) = univ := by rwa [hb,biUnion_range] at hCov
  let f (x : M) (y : E) := if L x y ∈ (e x).target then (e x).symm (L x y) else x
  have hfm (x : M) : Measurable (f x) := by
    let g (w : Plane) := if w ∈ (e x).target then (e x).symm w else x
    have hg : Measurable g :=
      ContinuousOn.measurable_piecewise (e x).continuousOn_symm continuousOn_const
        (e x).open_target.measurableSet
    exact hg.comp (L x).continuous.measurable
  let A (x : M) := (L x) ⁻¹' (e x).target ∩ {y | S.position (f x y) = y}
  have hAm (x : M) : MeasurableSet (A x) :=
    ((L x).continuous.measurable (e x).open_target.measurableSet).inter
      (measurableSet_eq_fun (S.proper.continuous.measurable.comp (hfm x)) measurable_id)
  have hImage (x : M) : A x = S.position '' U x := by
    ext y
    constructor
    · rintro ⟨hy,he⟩
      change L x y ∈ (e x).target at hy
      have h := (e x).map_target hy
      have hf : f x y = (e x).symm (L x y) := by simp only [f,hy,ite_true]
      exact ⟨f x y,hf.symm ▸ h,he⟩
    · rintro ⟨z,hz,rfl⟩
      have heq : e x z = L x (S.position z) := hProj x hz
      have hy : L x (S.position z) ∈ (e x).target := heq ▸ (e x).map_source hz
      refine ⟨hy,?_⟩
      have hf : f x (S.position z) = z := by
        simp only [f, hy, ite_true]
        rw [← heq, (e x).left_inv hz]
      exact congrArg S.position hf
  let p (n : ℕ) (y : range S.position) := (y : E) ∈ A (b n)
  have hp (y : range S.position) : ∃ n, p n y := by
    obtain ⟨z,hz⟩ := y.property
    have h : z ∈ ⋃ n, U (b n) := hB.symm ▸ mem_univ z
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    refine ⟨n,?_⟩
    change (y : E) ∈ A (b n)
    rw [hImage]
    exact ⟨z,hn,hz⟩
  let σ (y : range S.position) := f (b (Nat.find (hp y))) y
  have hσ : Measurable σ :=
    Measurable.find (p := p) (fun n ↦ (hfm (b n)).comp measurable_subtype_coe)
      (fun n ↦ (hAm (b n)).preimage measurable_subtype_coe) hp
  exact ⟨σ,hσ,fun y ↦ (Nat.find_spec (hp y)).2⟩

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
