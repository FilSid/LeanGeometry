module

public import LeanGeometry.Ilmanen1995.AnnularChartDegrees
import LeanGeometry.Ilmanen1995.AnnularCenterEquiv

/-! # Density, covering degree and branch locus on the same filled fibre -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ

variable {X E : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : ℝ → Measure E} {Q : Set E}
    {f : X → E} {q : E} {r : ℝ}

/-- Identify all the indices at once, keeping the very same annuli,
counted measures, and radial coordinates. -/
public theorem IsBranchedShrinkerParametrization.annular_indices
    (hf : IsBranchedShrinkerParametrization ν Q f) (hq : q ∈ Q) (hr : 0 < r)
    (hm : HasAnnularDensityAt (ν (-1)) f q r) :
    HasAnnularDegreesAt (ν (-1)) f q r := by
  have : T2Space X := hf.t2
  obtain ⟨n,ψ,hn,he,hrad,hd,hcov,hK,hmeas,heq,κ,hκ,hl,hL⟩ := hm
  obtain ⟨w,hw⟩ := exists_annular_center_equiv hf.proper (hf.finite_fiber q) hr he hrad hd hcov
    (fun x _ ↦ by obtain ⟨e,_,hx,_⟩ := hf.conformal x; exact ⟨e,hx⟩)
  exact ⟨n,ψ,hn,he,hrad,hd,hcov,hK,hmeas,heq,κ,hκ,hl,hL,w,
    fun i ↦ ⟨hw i,hf.chart_index_of_annulus hq hr he hrad hd hcov i (w i).property (hw i) (hl i)⟩⟩

omit [FiniteDimensional ℝ E] in
/-- The density equals the unweighted cardinality of the material fibre
precisely when that fibre contains no branch point. -/
public theorem HasAnnularDegreesAt.density_eq_card_iff {μ : Measure E}
    (h : HasAnnularDegreesAt μ f q r) :
    letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
    Tendsto (fun s ↦ μ.real (ball q s) / (Real.pi * s^2)) (𝓝[>] 0)
      (𝓝 (Nat.card (f ⁻¹' {q}) : ℝ)) ↔ q ∉ f '' branchLocus f := by
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  obtain ⟨n,_,_,_,_,_,_,_,_,_,κ,hκ,_,hd,w,hw⟩ := h
  have hc : Nat.card (f ⁻¹' {q}) = n := by rw [← Nat.card_congr w]; simp
  have hsum : (∑ _i : Fin n, (1:ℕ)) = n := by simp
  have hone : ∀ i ∈ (Finset.univ : Finset (Fin n)), 1 ≤ κ i := fun i _ ↦ hκ i
  constructor
  · intro hl hb
    have he : Nat.card (f ⁻¹' {q}) = ∑ i, κ i :=
      Nat.cast_injective (R := ℝ) (tendsto_nhds_unique hl hd)
    have hall := (Finset.sum_eq_sum_iff_of_le hone).mp (hsum.trans (hc.symm.trans he))
    obtain ⟨y,hy,hyq⟩ := hb
    obtain ⟨i,hi⟩ := w.surjective ⟨y,hyq⟩
    have hb' : IsBranchPoint f (w i).val := by rw [hi]; exact hy
    exact ((hw i).2.2.2.mp hb').ne (hall i (Finset.mem_univ _))
  · intro hb
    have hk (i : Fin n) : κ i = 1 := by
      apply le_antisymm _ (hκ i)
      exact le_of_not_gt fun hgt ↦ hb ⟨_,(hw i).2.2.2.mpr hgt,(w i).property⟩
    simpa only [hk,hsum,hc] using hd

end LeanGeometry.Ilmanen1995
