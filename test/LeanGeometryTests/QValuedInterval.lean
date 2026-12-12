module

import LeanGeometry
import Mathlib.Util.AssertNoSorry

/-! Downstream checks for DLS using only the library entry point. -/

namespace LeanGeometryTests.QValuedInterval
open LeanGeometry.QValued MeasureTheory Set InnerProductSpace
attribute [local instance] matchingMetric

-- One map preserves all collapsed-ball bounds and the original constant.
example {n Q : ℕ} {B : Set ℝ} {K : NNReal}
    {f : ℝ → Sym (EuclideanSpace ℝ (Fin n)) Q}
    (hB : B.Nonempty) (hf : LipschitzOnWith K f B) :
    ∃ g : ℝ → Sym (EuclideanSpace ℝ (Fin n)) Q, LipschitzWith K g ∧ EqOn f g B ∧
      ∀ P R, (∀ x ∈ B, matchingDist (f x) (Sym.replicate Q P) ≤ R) →
        ∀ x, matchingDist (g x) (Sym.replicate Q P) ≤ R :=
  matching_line_lipschitz_extension hB hf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : ℕ} {a b : ℝ} {f : ℝ → Sym E Q}

-- The retraction is chosen before ε. The pair A = B is allowed here.
example {r : ℝ} (hr : 0 < r) (T : Sym E Q) (hs : ENNReal.ofReal (4*r) < dlsSeparation T) :
    ∃ θ : Sym E Q → Sym E Q, (∀ S, matchingDist (θ S) T ≤ r) ∧
      (∀ S, matchingDist S T ≤ r → θ S = S) ∧
      (∀ A B, matchingDist (θ A) (θ B) ≤ matchingDist A B) ∧
      ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ A B, r+ε ≤ matchingDist A T →
        matchingDist (θ A) (θ B) ≤ (1-δ)*matchingDist A B :=
  dls_lemma_3_7_uniform_of_separation hr T hs

example {X : Type*} [TopologicalSpace X] {Ω : Set X}
    {u : X → Sym E Q} (hu : ContinuousOn u Ω) :
    LowerSemicontinuousOn (fun x => dlsSupportCard (u x)) Ω ∧
      IsClosed {x : Ω | ∃ y : E, u x = Sym.replicate Q y} :=
  ⟨dls_sigma_lowerSemicontinuousOn hu,dls_full_multiplicity_isClosed hu⟩

variable [FiniteDimensional ℝ E]

-- Arbitrary Sobolev boundary data, without a pointwise continuity assumption.
example (hab : a < b) {D : ℝ → ℝ} (h : IsIntervalSobolevBound a b 2 f D) :
    ∃ g : ℝ → Sym E Q, IsIntervalDirMinimizing a b g ∧ HasIntervalTrace a b f (g a) (g b) ∧
      dlsSingularSet (Ioo a b) g = ∅ ∧ HarmonicOnNhd (fun x => sheetBarycenter (g x)) (Ioo a b) := by
  obtain ⟨g,hg,ht⟩ := dls_interval_dirichlet_of_sobolev hab h
  exact ⟨g,hg,ht,dls_interval_singularSet_empty hab hg,hg.barycenter_harmonic hab⟩

example (hab : a < b) (hf : IsIntervalDirMinimizing a b f)
    {B : ℝ → ℝ} (hB : IsLeastIntervalSobolevBound a b 2 f B)
    {g : ℝ → Sym E Q} {D : ℝ → ℝ} (ht : HasIntervalTrace a b g (f a) (f b))
    (hD : IsLeastIntervalSobolevBound a b 2 g D) :
    matchingDist (f a) (f b)^2 / (b-a) ≤ ∫ x in Icc a b, (D x)^2 :=
  (hf.energy hab hB).2.symm.trans_le (hf.le_of_trace hab hB ht hD)

example (hab : a < b) (hf : IsIntervalDirMinimizing a b f) (T : Sym E Q)
    {r : ℝ} (hr : 0 ≤ r) (hs : ENNReal.ofReal (4*r) < dlsSeparation T)
    (ha : matchingDist (f a) T ≤ r) (hb : matchingDist (f b) T ≤ r) :
    ∀ x ∈ Icc a b, matchingDist (f x) T ≤ r :=
  dls_interval_maximum hab hf hr hs ha hb

example (hab : a < b) (hQ : 1 < Q) (hf : IsIntervalDirMinimizing a b f) (T : Sym E Q)
    (ha : matchingDist (f a) T ≤ dlsDecompositionConstant Q * Metric.diam {x | x ∈ T})
    (hb : matchingDist (f b) T ≤ dlsDecompositionConstant Q * Metric.diam {x | x ∈ T}) :
    ∃ K L : ℕ, 0 < K ∧ 0 < L ∧ K + L = Q ∧
      ∃ (g : ℝ → Sym E K) (h : ℝ → Sym E L),
        IsIntervalDirMinimizing a b g ∧ IsIntervalDirMinimizing a b h ∧
        ∀ x ∈ Icc a b, (g x).val + (h x).val = (f x).val :=
  dls_interval_decomposition hab hQ hf T ha hb

example [NeZero Q] (hab : a < b) (hf : IsIntervalDirMinimizing a b f) {ζ : ℝ → E}
    (hζ : HarmonicOnNhd ζ (Ioo a b)) :
    ∃ g : ℝ → Sym E Q, IsIntervalDirMinimizing a b g ∧
      ∀ t ∈ Ioo a b, g t = (f t).map (fun z => z + ζ t) :=
  hf.add_harmonic hab hζ

-- A collapsed interior point with zero barycenter excludes positive energy.
example [NeZero Q] (hab : a < b) (hf : IsIntervalDirMinimizing a b f)
    (hmean : ∀ t ∈ Ioo a b, sheetBarycenter (f t) = 0)
    {x : ℝ} (hx : x ∈ Ioo a b) {P : E} (hp : f x = Sym.replicate Q P)
    {B : ℝ → ℝ} (hB : IsLeastIntervalSobolevBound a b 2 f B) :
    (∫ t in Icc a b, (B t)^2) = 0 :=
  (dls_interval_centered_collapse_energy hab hf hmean hx hp hB).2

-- Equal endpoints give zero energy for every multiplicity.
example (hab : a < b) (A : Sym E Q) :
    ∃ (g : ℝ → Sym E Q) (B : ℝ → ℝ), g a = A ∧ g b = A ∧
      IsLeastIntervalSobolevBound a b 2 g B ∧ (∫ x in Icc a b, (B x)^2) = 0 ∧
      dlsSingularSet (Ioo a b) g = ∅ := by
  obtain ⟨g, hg, ha, hb⟩ := dls_interval_dirichlet_exists hab A A
  obtain ⟨B, hB, _⟩ := hg.2
  refine ⟨g, B, ha, hb, hB, ?_, dls_interval_singularSet_empty hab hg⟩
  rw [(hg.energy hab hB).2, ha, hb, matchingDist_self]
  simp

-- Two sheets leave the same endpoint and finish at 0 and 1. The infimum
-- of the energy is attained and equals 1, and no interior point is singular.
example :
    let T := forgetLabels (WithLp.toLp 2 (fun i : Fin 2 => (i.val : ℝ)))
    ∃ (g : ℝ → Sym ℝ 2) (D : ℝ → ℝ),
      IsIntervalDirMinimizing 0 1 g ∧ g 0 = Sym.replicate 2 0 ∧ g 1 = T ∧
      IsLeastIntervalSobolevBound 0 1 2 g D ∧ (∫ t in Icc (0:ℝ) 1, (D t)^2) = 1 ∧
      dlsSingularSet (Ioo 0 1) g = ∅ := by
  intro T
  obtain ⟨g,hg,ha,hb⟩ :=
    dls_interval_dirichlet_exists (show (0:ℝ) < 1 from zero_lt_one) (Sym.replicate 2 0) T
  obtain ⟨D,hD,_⟩ := hg.2
  refine ⟨g,D,hg,ha,hb,hD,?_,dls_interval_singularSet_empty zero_lt_one hg⟩
  rw [(hg.energy zero_lt_one hD).2,ha,hb,matchingDist_comm]
  dsimp only [T]
  rw [matchingDist_forgetLabels_replicate,PiLp.dist_eq_of_L2,Fin.sum_univ_two]
  simp

assert_no_sorry LeanGeometry.QValued.HasIntervalTrace
assert_no_sorry LeanGeometry.QValued.IsDLSRegularAt
assert_no_sorry LeanGeometry.QValued.IsDLSRegularAt.congr
assert_no_sorry LeanGeometry.QValued.IsIntervalDirMinimizing
assert_no_sorry LeanGeometry.QValued.IsIntervalDirMinimizing.add_affine
assert_no_sorry LeanGeometry.QValued.IsIntervalDirMinimizing.add_harmonic
assert_no_sorry LeanGeometry.QValued.IsIntervalDirMinimizing.add_harmonic_of_continuousOn
assert_no_sorry LeanGeometry.QValued.IsIntervalDirMinimizing.barycenter_affine
assert_no_sorry LeanGeometry.QValued.IsIntervalDirMinimizing.barycenter_harmonic
assert_no_sorry LeanGeometry.QValued.IsIntervalDirMinimizing.centered
assert_no_sorry LeanGeometry.QValued.IsIntervalDirMinimizing.energy
assert_no_sorry LeanGeometry.QValued.IsIntervalDirMinimizing.le_of_trace
assert_no_sorry LeanGeometry.QValued.IsIntervalDirMinimizing.lipschitzOn
assert_no_sorry LeanGeometry.QValued.IsIntervalSobolevBound.congr
assert_no_sorry LeanGeometry.QValued.IsIntervalSobolevBound.dist_le_integral
assert_no_sorry LeanGeometry.QValued.IsIntervalSobolevBound.existsUnique_trace
assert_no_sorry LeanGeometry.QValued.IsLeastIntervalSobolevBound.congr
assert_no_sorry LeanGeometry.QValued.centeredSheets
assert_no_sorry LeanGeometry.QValued.centeredSheets_add
assert_no_sorry LeanGeometry.QValued.centeredSheets_of_labels
assert_no_sorry LeanGeometry.QValued.dlsDecompositionConstant
assert_no_sorry LeanGeometry.QValued.dlsDecompositionConstant_pos
assert_no_sorry LeanGeometry.QValued.dlsSeparation_lt_top_iff
assert_no_sorry LeanGeometry.QValued.dlsSingularSet
assert_no_sorry LeanGeometry.QValued.dlsSingularSet_congr
assert_no_sorry LeanGeometry.QValued.dlsSupportCard
assert_no_sorry LeanGeometry.QValued.dlsSupportCard_le_of_matchingDist
assert_no_sorry LeanGeometry.QValued.dlsSupportCard_le_one_iff
assert_no_sorry LeanGeometry.QValued.dls_decomposition_maps
assert_no_sorry LeanGeometry.QValued.dls_decomposition_radius
assert_no_sorry LeanGeometry.QValued.dls_decomposition_radius_eighth
assert_no_sorry LeanGeometry.QValued.dls_decomposition_radius_of_scale
assert_no_sorry LeanGeometry.QValued.dls_double_separation_constant_le
assert_no_sorry LeanGeometry.QValued.dls_erratum_b_prime
assert_no_sorry LeanGeometry.QValued.dls_erratum_common_labels
assert_no_sorry LeanGeometry.QValued.dls_erratum_formula
assert_no_sorry LeanGeometry.QValued.dls_erratum_lemma_2_1
assert_no_sorry LeanGeometry.QValued.dls_erratum_uniform_retraction
assert_no_sorry LeanGeometry.QValued.dls_full_multiplicity_isClosed
assert_no_sorry LeanGeometry.QValued.dls_geodesic_factor
assert_no_sorry LeanGeometry.QValued.dls_hirsch_small_ball_retraction
assert_no_sorry LeanGeometry.QValued.dls_interval_affine_sheets
assert_no_sorry LeanGeometry.QValued.dls_interval_analytic_sheets
assert_no_sorry LeanGeometry.QValued.dls_interval_centered_collapse_energy
assert_no_sorry LeanGeometry.QValued.dls_interval_collapse
assert_no_sorry LeanGeometry.QValued.dls_interval_decomposition
assert_no_sorry LeanGeometry.QValued.dls_interval_decomposition_one_obstruction
assert_no_sorry LeanGeometry.QValued.dls_interval_dirichlet_exists
assert_no_sorry LeanGeometry.QValued.dls_interval_dirichlet_of_sobolev
assert_no_sorry LeanGeometry.QValued.dls_interval_distance_eq
assert_no_sorry LeanGeometry.QValued.dls_interval_full_multiplicity
assert_no_sorry LeanGeometry.QValued.dls_interval_geodesic
assert_no_sorry LeanGeometry.QValued.dls_interval_harmonic_dichotomy
assert_no_sorry LeanGeometry.QValued.dls_interval_interpolation
assert_no_sorry LeanGeometry.QValued.dls_interval_maximum
assert_no_sorry LeanGeometry.QValued.dls_interval_minimizing_iff
assert_no_sorry LeanGeometry.QValued.dls_interval_minimizing_iff_affine_sheets
assert_no_sorry LeanGeometry.QValued.dls_interval_singularSet_empty
assert_no_sorry LeanGeometry.QValued.dls_lemma_3_7_corrected
assert_no_sorry LeanGeometry.QValued.dls_lemma_3_7_diagonal_counterexample
assert_no_sorry LeanGeometry.QValued.dls_lemma_3_7_published_map_counterexample
assert_no_sorry LeanGeometry.QValued.dls_lemma_3_7_uniform
assert_no_sorry LeanGeometry.QValued.dls_lemma_3_7_uniform_of_separation
assert_no_sorry LeanGeometry.QValued.dls_original_annulus_isometry_counterexample
assert_no_sorry LeanGeometry.QValued.dls_segment_maximum
assert_no_sorry LeanGeometry.QValued.dls_sigma_lowerSemicontinuousOn
assert_no_sorry LeanGeometry.QValued.dls_singularSet_relatively_closed
assert_no_sorry LeanGeometry.QValued.dls_small_ball_splitting
assert_no_sorry LeanGeometry.QValued.dls_support_lowerSemicontinuous
assert_no_sorry LeanGeometry.QValued.eq_lineMap_of_harmonic
assert_no_sorry LeanGeometry.QValued.exists_lineMap_of_harmonic
assert_no_sorry LeanGeometry.QValued.exists_optimal_labels
assert_no_sorry LeanGeometry.QValued.harmonic_lineMap
assert_no_sorry LeanGeometry.QValued.hasIntervalTrace_iff
assert_no_sorry LeanGeometry.QValued.hasWeakIntervalDeriv_of_absolutelyContinuousOnInterval
assert_no_sorry LeanGeometry.QValued.hirschRadial
assert_no_sorry LeanGeometry.QValued.hirschRadial_erratum_annulus
assert_no_sorry LeanGeometry.QValued.hirschRadial_fixed
assert_no_sorry LeanGeometry.QValued.hirschRadial_map
assert_no_sorry LeanGeometry.QValued.hirschRadial_norm
assert_no_sorry LeanGeometry.QValued.hirschRadial_uniform
assert_no_sorry LeanGeometry.QValued.hirschTaper
assert_no_sorry LeanGeometry.QValued.hirschTaper_bounds
assert_no_sorry LeanGeometry.QValued.hirschTaper_le_tail
assert_no_sorry LeanGeometry.QValued.hirschTaper_zero
assert_no_sorry LeanGeometry.QValued.hirsch_b5_corrected
assert_no_sorry LeanGeometry.QValued.interval_bound_eq_speed
assert_no_sorry LeanGeometry.QValued.interval_bound_of_dist_le
assert_no_sorry LeanGeometry.QValued.interval_bound_of_dist_le_lp
assert_no_sorry LeanGeometry.QValued.interval_energy_gap
assert_no_sorry LeanGeometry.QValued.isIntervalDirMinimizing_iff_trace_comparison
assert_no_sorry LeanGeometry.QValued.isOpen_dls_regular
assert_no_sorry LeanGeometry.QValued.matchingDist_forgetLabels_replicate
assert_no_sorry LeanGeometry.QValued.matchingDist_one_replicate
assert_no_sorry LeanGeometry.QValued.matchingDist_sq_centered_add
assert_no_sorry LeanGeometry.QValued.matchingDist_sq_le_add
assert_no_sorry LeanGeometry.QValued.matching_bounded_lipschitz_extension
assert_no_sorry LeanGeometry.QValued.matching_extend_closed_line
assert_no_sorry LeanGeometry.QValued.matching_interpolate_pair
assert_no_sorry LeanGeometry.QValued.matching_line_lipschitz_extension
assert_no_sorry LeanGeometry.QValued.matching_retraction_of_convex
assert_no_sorry LeanGeometry.QValued.matching_retraction_preserving_bounds
assert_no_sorry LeanGeometry.QValued.matching_split_of_partition
assert_no_sorry LeanGeometry.QValued.ofReal_lt_dlsSeparation_iff
assert_no_sorry LeanGeometry.QValued.optimal_pairing_add
assert_no_sorry LeanGeometry.QValued.optimal_pairing_monotone
assert_no_sorry LeanGeometry.QValued.optimal_pairing_no_crossing
assert_no_sorry LeanGeometry.QValued.sheetBarycenter
assert_no_sorry LeanGeometry.QValued.sheetBarycenter_add
assert_no_sorry LeanGeometry.QValued.sheetBarycenter_of_labels
assert_no_sorry LeanGeometry.QValued.sheetBarycenter_replicate
assert_no_sorry LeanGeometry.QValued.sheets_range
assert_no_sorry LeanGeometry.QValued.sum_sq_barycenter_split

end LeanGeometryTests.QValuedInterval
