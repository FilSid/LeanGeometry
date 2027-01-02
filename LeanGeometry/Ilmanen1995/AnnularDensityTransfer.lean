module

public import LeanGeometry.Ilmanen1995.FilledIndexDensity
import LeanGeometry.Ilmanen1995.AnnularChartFibers

/-! # Densities on a given finite annular mass decomposition

The sum of the measured indices is the ambient density. Finiteness of
the individual ball masses at small radii follows from the positivity
of the individual limits. Only the absence of a mass at the centre
is required to pass from the punctured ball to the whole ball.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {q : E} {r : ℝ}

/-- Add the positive limits of finitely many counted annular densities,
using exactly the given identity of measures. -/
public theorem tendsto_annular_density_sum {μ : Measure E} {n : ℕ}
    (hr : 0 < r) (hz : μ {q} = 0) (m : Fin n → Measure E) (κ : Fin n → ℕ)
    (hs : μ.restrict (ball q r \ {q}) = ∑ i, m i)
    (hκ : ∀ i, 0 < κ i)
    (hlim : ∀ i, Tendsto (fun s ↦ (m i).real (ball q s) / (Real.pi * s^2))
      (𝓝[>] 0) (𝓝 (κ i : ℝ))) :
    Tendsto (fun s ↦ μ.real (ball q s) / (Real.pi * s^2))
      (𝓝[>] 0) (𝓝 ((∑ i, κ i : ℕ) : ℝ)) := by
  have hfin : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i, m i (ball q s) ≠ ⊤ := by
    refine eventually_all.mpr fun i ↦ ?_
    filter_upwards [(hlim i).eventually (lt_mem_nhds
      (show (0:ℝ) < κ i by exact_mod_cast hκ i))] with s hs'
    intro he
    simp [Measure.real,he] at hs'
  rw [Nat.cast_sum]
  apply (tendsto_finsetSum Finset.univ (fun i _ ↦ hlim i)).congr'
  filter_upwards [Ioc_mem_nhdsGT hr,hfin] with s hs' hf
  have he : μ (ball q s) = ∑ i, m i (ball q s) := by
    rw [← Measure.sum_fintype] at hs
    have h := congrArg (fun t : Measure E ↦ t (ball q s)) hs
    rwa [Measure.restrict_apply measurableSet_ball,← inter_sdiff_assoc,
      inter_eq_left.mpr (ball_subset_ball hs'.2),measure_sdiff_null hz,
      Measure.sum_apply _ measurableSet_ball,tsum_fintype] at h
  simp only [Measure.real,he,ENNReal.toReal_sum (fun i _ ↦ hf i),Finset.sum_div]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The local area identity determines the density of a counted
annulus directly from the leading Taylor term of the filling. -/
public theorem HasRadialFirstTerm.tendsto_counted_density
    {Y : Type*} {g : Y → E} {G : ℂ → E} {n : ℕ} {c : ℝ} (h : HasRadialFirstTerm G n c)
    (hcount : ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y ∈ ball q s \ {q},
      Nat.card ↥(g ⁻¹' {y}) = Nat.card ↥(ball (0:ℂ) R ∩ G ⁻¹' {y-q}) ∧
      (ball (0:ℂ) R ∩ G ⁻¹' {y-q}).Finite) :
    Tendsto (fun s ↦
      ((μHE[2] : Measure E).withDensity (fun z ↦ (Nat.card ↥(g ⁻¹' {z}) : ℝ≥0∞))).real
        (ball q s) / (Real.pi * s^2)) (𝓝[>] 0) (𝓝 ((n : ℝ) + 1)) := by
  refine h.tendsto_density (m := fun s ↦
    ((μHE[2] : Measure E).withDensity (fun z ↦ (Nat.card ↥(g ⁻¹' {z}) : ℝ≥0∞))).real
      (ball q s)) ?_
  filter_upwards [h.eventually_chart_regular,hcount] with R hr hc
  filter_upwards [hc] with s hs
  exact counted_area_eq_chart_integral h.center hr.1 hr.2 hs

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {f : X → E} {ν : ℝ → Measure E} {Q : Set E}

/-- The given annular decomposition of the same filled surface already
determines the individual positive limits and their total. -/
public theorem IsBranchedShrinkerParametrization.annular_density_of_mass
    (hf : IsBranchedShrinkerParametrization ν Q f) (hq : q ∈ Q) (hr : 0 < r)
    (hz : ν (-1) {q} = 0) (hm : HasAnnularMassAt (ν (-1)) f q r) :
    HasAnnularDensityAt (ν (-1)) f q r := by
  have : T2Space X := hf.t2
  obtain ⟨n,ψ,hn,he,hrad,hd,hcov,hK,hmeas,heq⟩ := hm
  let m (i : Fin n) := (μHE[2] : Measure E).withDensity
    (fun z ↦ (Nat.card ↥((f ∘ ψ i) ⁻¹' {z}) : ℝ≥0∞))
  have hlim (i : Fin n) : ∃ k : ℕ, 0 < k ∧
      Tendsto (fun s ↦ (m i).real (ball q s) / (Real.pi * s^2)) (𝓝[>] 0) (𝓝 (k : ℝ)) := by
    obtain ⟨x,hxq,hcl⟩ := exists_center_of_radial_annulus hf.proper i hr hrad
    obtain ⟨e,_,hx,hs,hc⟩ := hf.conformal x
    obtain ⟨k,c,hk⟩ := hasRadialFirstTerm_of_conformal_chart
      (show f x ∈ Q by rwa [hxq]) hf.isDiscrete_preimage e hx hs hc
    refine ⟨k+1,Nat.succ_pos k,?_⟩
    rw [Nat.cast_add,Nat.cast_one]
    exact hk.tendsto_counted_density
      (annular_chart_fibers hf.proper hf.finite_fiber hr he hrad hd hcov i hxq hcl e hx)
  choose κ hκ hl using hlim
  exact ⟨n,ψ,hn,he,hrad,hd,hcov,hK,hmeas,heq,κ,hκ,hl,
    tendsto_annular_density_sum hr hz m κ heq hκ hl⟩

/-- Upgrade the original mass-only statement to a degree statement on
the same annuli without selecting a second set of radii. -/
public theorem IsBranchedShrinkerParametrization.annular_indices_of_mass
    (hf : IsBranchedShrinkerParametrization ν Q f) (hq : q ∈ Q) (hr : 0 < r)
    (hz : ν (-1) {q} = 0) (hm : HasAnnularMassAt (ν (-1)) f q r) :
    HasAnnularDegreesAt (ν (-1)) f q r :=
  hf.annular_indices hq hr (hf.annular_density_of_mass hq hr hz hm)

end LeanGeometry.Ilmanen1995
