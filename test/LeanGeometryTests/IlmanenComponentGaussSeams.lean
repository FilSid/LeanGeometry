module

import LeanGeometry.Ilmanen1995.ComponentGaussSeams
import LeanGeometry.Ilmanen1995.AtlasHighTiltArea
import LeanGeometry.Ilmanen1995.AtlasGenusLimitPlaneRetraction
import LeanGeometry.Ilmanen1995.AtlasGenusTrappedVerticalArea
import Mathlib.Tactic.Linarith
import Mathlib.Util.AssertNoSorry

/-! # Fixed-window Gauss seams on one component and simultaneous projection -/

namespace LeanGeometryTests.IlmanenComponentGaussSeams

open Filter Function MeasureTheory Set Topology LeanGeometry.Ilmanen1995
open scoped ContDiff ENNReal Topology

local notation "Plane" => ℝ × ℝ

section Seams

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M]
    [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

example
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (hC3 : ∀ k i, ContDiffOn ℝ 3 ((S k).position ∘ (S k).inverse i) ((S k).charts i).target)
    {e : Fin 2 → E} (he : Orthonormal ℝ e)
    {comp : ℕ → Set M} {U : Set E} {y : E} {r : ℝ} (hr : 0 < r)
    (hU : Metric.closedBall y (2 * r) ⊆ U)
    (hc : ∀ᶠ k in atTop, IsClosed (comp k) ∧ IsOpen (comp k ∩ (S k).position ⁻¹' U))
    (harea : ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop,
      (S k).area (comp k ∩ (S k).position ⁻¹' Metric.ball y (2 * r) ∩
        {z | (1 / 128 : ℝ) ≤ (S k).gaussTilt e (1 / 256) z}) ≤ ENNReal.ofReal η)
    {C : ℝ} (hcurv : ∀ᶠ k in atTop, (S k).curvatureEnergyMeasure.real (Metric.ball y (2 * r)) ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ u ∈ Ioo (1 : ℝ) 2,
      ∃ L : RegularMaterialScalarLevel (S k) ((S k).gaussTilt e (1 / 256)),
        L.value ∈ Ioo (1 / 128 : ℝ) (1 / 64) ∧ L.TransverseToSphere y (r * u) ∧
        L.arclength (comp k ∩ (S k).position ⁻¹' Metric.ball y (r * u)) ≤ ENNReal.ofReal ε ∧
        ∃ (n : ℕ) (K : Fin n → Set M),
          (∀ j, IsCompact (K j) ∧ IsConnected (K j)) ∧
          Pairwise (fun i j ↦ Disjoint (K i) (K j)) ∧
          (⋃ j, K j) = comp k ∩ (S k).position ⁻¹' Metric.closedBall y (r * u) ∩
            (S k).gaussTilt e (1 / 256) ⁻¹' {L.value} ∧
          (∑ j, ENNReal.ofReal (Metric.diam ((S k).position '' K j))) ≤ ENNReal.ofReal ε :=
  eventually_exists_singleFrame_clipped_gauss_cut_in S hC3 he hr hU hc harea hcurv hε

example
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (hC3 : ∀ k i, ContDiffOn ℝ 3 ((S k).position ∘ (S k).inverse i) ((S k).charts i).target)
    {Λ : Measure E} (hΛ : VagueMeasureTendsto (fun k ↦ (S k).curvatureEnergyMeasure) atTop Λ)
    {ι : Type*} [Fintype ι] {e : ι → Fin 2 → E} (he : ∀ i, Orthonormal ℝ (e i))
    {comp : ι → ℕ → Set M} {U : ι → Set E} {y : ι → E} {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (hU : ∀ i, Metric.closedBall (y i) (2 * r) ⊆ U i)
    (hc : ∀ i, ∀ᶠ k in atTop, IsClosed (comp i k) ∧ IsOpen (comp i k ∩ (S k).position ⁻¹' U i))
    (harea : ∀ i, ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop,
      (S k).area (comp i k ∩ (S k).position ⁻¹' Metric.ball (y i) (2 * r) ∩
        {z | (1 / 128 : ℝ) ≤ (S k).gaussTilt (e i) (1 / 256) z}) ≤ ENNReal.ofReal η)
    (q : ∀ i, E → Submodule.span ℝ (range (e i)))
    (hq : ∀ i, ∀ a ∈ Metric.ball (y i) (2 * r), ∀ b ∈ Metric.ball (y i) (2 * r),
      dist (q i a) (q i b) ≤ (33 / 32 : ℝ) * dist a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ D : ∀ i, ProjectedGaussSeam (S k) (e i) (comp i k) (y i) r (κ * r) (q i),
      (∑ i, (D i).L.arclength (comp i k ∩ (S k).position ⁻¹' Metric.ball (y i) (r * (D i).u))) ≤
        ENNReal.ofReal ε ∧
      (∑ i, ∑ j, ENNReal.ofReal (Metric.diam ((S k).position '' (D i).K j))) ≤ ENNReal.ofReal ε ∧
      (∑ i, ∑ v ∈ (D i).t, (D i).d v) ≤ ε :=
  eventually_exists_projectedGaussSeams S hC3 hΛ he hr hκ hU hc harea q hq hε

-- Arbitrary nonempty tilt intervals use their actual width in coarea.
example
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (hC3 : ∀ k i, ContDiffOn ℝ 3 ((S k).position ∘ (S k).inverse i) ((S k).charts i).target)
    {e : Fin 2 → E} (he : Orthonormal ℝ e) {a b : ℝ} (hab : a < b)
    {comp : ℕ → Set M} {U : Set E} {y : E} {r : ℝ} (hr : 0 < r)
    (hU : Metric.closedBall y (2 * r) ⊆ U)
    (hc : ∀ᶠ k in atTop, IsClosed (comp k) ∧ IsOpen (comp k ∩ (S k).position ⁻¹' U))
    (harea : ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop,
      (S k).area (comp k ∩ (S k).position ⁻¹' Metric.ball y (2 * r) ∩
        {z | a ≤ (S k).gaussTilt e (1 / 256) z}) ≤ ENNReal.ofReal η)
    {C : ℝ} (hcurv : ∀ᶠ k in atTop, (S k).curvatureEnergyMeasure.real (Metric.ball y (2 * r)) ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ u ∈ Ioo (1 : ℝ) 2,
      ∃ L : RegularMaterialScalarLevel (S k) ((S k).gaussTilt e (1 / 256)),
        L.value ∈ Ioo a b ∧ L.TransverseToSphere y (r * u) ∧
        L.arclength (comp k ∩ (S k).position ⁻¹' Metric.ball y (r * u)) ≤ ENNReal.ofReal ε ∧
        ∃ (n : ℕ) (K : Fin n → Set M),
          (∀ j, IsCompact (K j) ∧ IsConnected (K j)) ∧
          Pairwise (fun i j ↦ Disjoint (K i) (K j)) ∧
          (⋃ j, K j) = comp k ∩ (S k).position ⁻¹' Metric.closedBall y (r * u) ∩
            (S k).gaussTilt e (1 / 256) ⁻¹' {L.value} ∧
          (∑ j, ENNReal.ofReal (Metric.diam ((S k).position '' K j))) ≤ ENNReal.ofReal ε :=
  eventually_exists_singleFrame_clipped_gauss_cut_in_of_lt S hC3 he hab hr hU hc harea hcurv hε

example
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (hC3 : ∀ k i, ContDiffOn ℝ 3 ((S k).position ∘ (S k).inverse i) ((S k).charts i).target)
    {Λ : Measure E} (hΛ : VagueMeasureTendsto (fun k ↦ (S k).curvatureEnergyMeasure) atTop Λ)
    {ι : Type*} [Fintype ι] {e : ι → Fin 2 → E} (he : ∀ i, Orthonormal ℝ (e i))
    {a b : ℝ} (hab : a < b)
    {comp : ι → ℕ → Set M} {U : ι → Set E} {y : ι → E} {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (hU : ∀ i, Metric.closedBall (y i) (2 * r) ⊆ U i)
    (hc : ∀ i, ∀ᶠ k in atTop, IsClosed (comp i k) ∧ IsOpen (comp i k ∩ (S k).position ⁻¹' U i))
    (harea : ∀ i, ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop,
      (S k).area (comp i k ∩ (S k).position ⁻¹' Metric.ball (y i) (2 * r) ∩
        {z | a ≤ (S k).gaussTilt (e i) (1 / 256) z}) ≤ ENNReal.ofReal η)
    (q : ∀ i, E → Submodule.span ℝ (range (e i)))
    (hq : ∀ i, ∀ a ∈ Metric.ball (y i) (2 * r), ∀ b ∈ Metric.ball (y i) (2 * r),
      dist (q i a) (q i b) ≤ (33 / 32 : ℝ) * dist a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ D : ∀ i, ProjectedGaussSeam (S k) (e i) (comp i k) (y i) r (κ * r) (q i) a b,
      (∑ i, (D i).L.arclength (comp i k ∩ (S k).position ⁻¹' Metric.ball (y i) (r * (D i).u))) ≤
        ENNReal.ofReal ε ∧
      (∑ i, ∑ j, ENNReal.ofReal (Metric.diam ((S k).position '' (D i).K j))) ≤ ENNReal.ofReal ε ∧
      (∑ i, ∑ v ∈ (D i).t, (D i).d v) ≤ ε :=
  eventually_exists_projectedGaussSeams_of_lt S hC3 hΛ he hab hr hκ hU hc harea q hq hε

end Seams

example
    {M : Type} {E : Type*} {ι : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E)
    {e₀ : Fin 2 → E} (he₀ : Orthonormal ℝ e₀)
    (L₀ : RegularMaterialScalarLevel S (S.gaussTilt e₀ (1 / 256)))
    (hL₀_val : L₀.value ∈ Ioo (1 / 128 : ℝ) (1 / 64))
    (comp : Set M) (U_amb : Set E)
    (hcomp_closed : IsClosed comp)
    (hcomp_open : IsOpen (comp ∩ S.position ⁻¹' U_amb))
    (y x₀ : E) {R_clip r R' R_i S_tot κ : ℝ}
    (hR_clip : 0 < R_clip) (hr : 0 < r) (hR' : 0 < R') (hStot : 0 ≤ S_tot)
    (hcb_sub : Metric.closedBall y R_clip ⊆ U_amb)
    (hr4_le : r / 4 ≤ R') (hRi : (51 / 50 : ℝ) * R' ≤ R_i)
    (hEmb_area : ∀ s ∈ Ioc (0 : ℝ) R_i,
      S.area.real (comp ∩ S.position ⁻¹' Metric.ball x₀ s) < Real.pi * (1 + 1 / 8) * s ^ 2)
    (t_both : Finset ι) (p_both : ι → Submodule.span ℝ (range e₀)) (d_both : ι → ℝ)
    (hd_both : ∀ v ∈ t_both, 0 ≤ d_both v)
    (hpw : ∀ v ∈ t_both, ∀ w ∈ t_both, v ≠ w →
      Disjoint (Metric.closedBall (p_both v) (d_both v)) (Metric.closedBall (p_both w) (d_both w)))
    (hsum : (∑ v ∈ t_both, d_both v) ≤ S_tot)
    (hsum_R' : (∑ v ∈ t_both, d_both v) ≤ R' / 100)
    (hball_in : ∀ v ∈ t_both,
      Metric.closedBall (p_both v) (d_both v) ⊆
        Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto x₀) R')
    (hSph_avoid : ∀ z ∈ comp, S.position z ∈ Metric.sphere y R_clip →
      ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ S.position) z ∉
        Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto x₀) R')
    (hSeam_cov : (((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ S.position) ''
        (comp ∩ S.position ⁻¹' Metric.closedBall y R_clip ∩
          S.gaussTilt e₀ (1 / 256) ⁻¹' {L₀.value})) ∩
        Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto x₀) R' ⊆
      ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v))
    (hArclength : L₀.arclength (comp ∩ S.position ⁻¹' Metric.ball y R_clip) ≤ ENNReal.ofReal (κ * r))
    (hArea_lo : ENNReal.ofReal ((1 / 2) * Real.pi * (r / 4) ^ 2) ≤
      S.area ((comp ∩ S.position ⁻¹' Metric.ball y R_clip ∩
        {z | S.gaussTilt e₀ (1 / 256) z < L₀.value}) ∩ S.position ⁻¹' Metric.ball x₀ (r / 4)))
    (hTrap_lt : 8 * S_tot * (κ * r) < (1 / 2) * Real.pi * (r / 4) ^ 2)
    (hInBall : ∀ z ∈ comp ∩ S.position ⁻¹' Metric.ball y R_clip ∩
        {z | S.gaussTilt e₀ (1 / 256) z < L₀.value},
      ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ S.position) z ∈
        Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto x₀) R' \
          ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v) →
      S.position z ∈ Metric.ball x₀ ((51 / 50 : ℝ) * R')) :
    let P₀ := Submodule.span ℝ (range e₀)
    let g₀ := P₀.orthogonalProjectionOnto ∘ S.position
    let U_low := comp ∩ S.position ⁻¹' Metric.ball y R_clip ∩
      {z | S.gaussTilt e₀ (1 / 256) z < L₀.value}
    let B_both := Metric.ball (P₀.orthogonalProjectionOnto x₀) R' \
      ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v)
    (∀ w ∈ B_both, (U_low ∩ g₀ ⁻¹' {w}).Finite ∧ Nat.card ↥(U_low ∩ g₀ ⁻¹' {w}) = 1) ∧
      IsCoveringMapOn (U_low.domRestrict g₀) B_both ∧
      (∀ z ∈ U_low, g₀ z ∈ B_both → S.position z ∈ Metric.ball x₀ ((51 / 50 : ℝ) * R')) :=
  card_eq_one_on_U_low_of_area_lower_in S he₀ L₀ hL₀_val comp U_amb hcomp_closed hcomp_open
    y x₀ hR_clip hr hR' hStot hcb_sub hr4_le hRi hEmb_area t_both p_both d_both hd_both hpw
    hsum hsum_R' hball_in hSph_avoid hSeam_cov hArclength hArea_lo hTrap_lt hInBall

-- The single-sheet covering argument only needs an upper tilt bound.
example
    {M : Type} {E : Type*} {ι : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E)
    {e₀ : Fin 2 → E} (he₀ : Orthonormal ℝ e₀)
    (L₀ : RegularMaterialScalarLevel S (S.gaussTilt e₀ (1 / 256)))
    (hL₀_val : L₀.value < 1 / 64)
    (comp : Set M) (U_amb : Set E)
    (hcomp_closed : IsClosed comp)
    (hcomp_open : IsOpen (comp ∩ S.position ⁻¹' U_amb))
    (y x₀ : E) {R_clip r R' R_i S_tot κ : ℝ}
    (hR_clip : 0 < R_clip) (hr : 0 < r) (hR' : 0 < R') (hStot : 0 ≤ S_tot)
    (hcb_sub : Metric.closedBall y R_clip ⊆ U_amb)
    (hr4_le : r / 4 ≤ R') (hRi : (51 / 50 : ℝ) * R' ≤ R_i)
    (hEmb_area : ∀ s ∈ Ioc (0 : ℝ) R_i,
      S.area.real (comp ∩ S.position ⁻¹' Metric.ball x₀ s) < Real.pi * (1 + 1 / 8) * s ^ 2)
    (t_both : Finset ι) (p_both : ι → Submodule.span ℝ (range e₀)) (d_both : ι → ℝ)
    (hd_both : ∀ v ∈ t_both, 0 ≤ d_both v)
    (hpw : ∀ v ∈ t_both, ∀ w ∈ t_both, v ≠ w →
      Disjoint (Metric.closedBall (p_both v) (d_both v)) (Metric.closedBall (p_both w) (d_both w)))
    (hsum : (∑ v ∈ t_both, d_both v) ≤ S_tot)
    (hsum_R' : (∑ v ∈ t_both, d_both v) ≤ R' / 100)
    (hball_in : ∀ v ∈ t_both,
      Metric.closedBall (p_both v) (d_both v) ⊆
        Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto x₀) R')
    (hSph_avoid : ∀ z ∈ comp, S.position z ∈ Metric.sphere y R_clip →
      ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ S.position) z ∉
        Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto x₀) R')
    (hSeam_cov : (((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ S.position) ''
        (comp ∩ S.position ⁻¹' Metric.closedBall y R_clip ∩
          S.gaussTilt e₀ (1 / 256) ⁻¹' {L₀.value})) ∩
        Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto x₀) R' ⊆
      ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v))
    (hArclength : L₀.arclength (comp ∩ S.position ⁻¹' Metric.ball y R_clip) ≤ ENNReal.ofReal (κ * r))
    (hArea_lo : ENNReal.ofReal ((1 / 2) * Real.pi * (r / 4) ^ 2) ≤
      S.area ((comp ∩ S.position ⁻¹' Metric.ball y R_clip ∩
        {z | S.gaussTilt e₀ (1 / 256) z < L₀.value}) ∩ S.position ⁻¹' Metric.ball x₀ (r / 4)))
    (hTrap_lt : 8 * S_tot * (κ * r) < (1 / 2) * Real.pi * (r / 4) ^ 2)
    (hInBall : ∀ z ∈ comp ∩ S.position ⁻¹' Metric.ball y R_clip ∩
        {z | S.gaussTilt e₀ (1 / 256) z < L₀.value},
      ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ S.position) z ∈
        Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto x₀) R' \
          ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v) →
      S.position z ∈ Metric.ball x₀ ((51 / 50 : ℝ) * R')) :
    let P₀ := Submodule.span ℝ (range e₀)
    let g₀ := P₀.orthogonalProjectionOnto ∘ S.position
    let U_low := comp ∩ S.position ⁻¹' Metric.ball y R_clip ∩
      {z | S.gaussTilt e₀ (1 / 256) z < L₀.value}
    let B_both := Metric.ball (P₀.orthogonalProjectionOnto x₀) R' \
      ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v)
    (∀ w ∈ B_both, (U_low ∩ g₀ ⁻¹' {w}).Finite ∧ Nat.card ↥(U_low ∩ g₀ ⁻¹' {w}) = 1) ∧
      IsCoveringMapOn (U_low.domRestrict g₀) B_both ∧
      (∀ z ∈ U_low, g₀ z ∈ B_both → S.position z ∈ Metric.ball x₀ ((51 / 50 : ℝ) * R')) :=
  card_eq_one_on_U_low_of_area_lower_in_of_lt S he₀ L₀ hL₀_val comp U_amb hcomp_closed hcomp_open
    y x₀ hR_clip hr hR' hStot hcb_sub hr4_le hRi hEmb_area t_both p_both d_both hd_both hpw
    hsum hsum_R' hball_in hSph_avoid hSeam_cov hArclength hArea_lo hTrap_lt hInBall

-- The projected cover contains the seam on precisely the material part
-- needed for the preceding single-sheet covering theorem.
example {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : ProperImmersedSurfaceSlice M E} {e : Fin 2 → E}
    {comp : Set M} {y : E} {r B : ℝ} {q : E → Submodule.span ℝ (range e)}
    (D : ProjectedGaussSeam S e comp y r B q) :
    let P := Submodule.span ℝ (range e)
    let seam := comp ∩ S.position ⁻¹' Metric.closedBall y (r * D.u) ∩
      S.gaussTilt e (1 / 256) ⁻¹' {D.L.value}
    D.L.arclength (comp ∩ S.position ⁻¹' Metric.ball y (r * D.u)) ≤ ENNReal.ofReal B ∧
    ((P.orthogonalProjectionOnto ∘ S.position) '' seam ∪ (q ∘ S.position) '' seam) ⊆
      ⋃ v ∈ D.t, Metric.closedBall (D.p v) (D.d v) := by
  intro P seam
  refine ⟨D.harc, ?_⟩
  unfold seam
  rw [← D.hunion, image_iUnion, image_iUnion]
  exact D.hcov

section Atlas

-- The actual atlas diagonal supplies the smooth slices, the curvature
-- budget, and the relatively open material components. The same normal
-- retraction supplies both the small-tilt frame and the corrected projection.
open scoped Manifold

local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)

variable [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ}
    {s t : ℕ → ℝ} {Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ}

example (hsel : HasGaussianBlowupSelection F μ y T s t S W (ν (-1)) Λ C B)
    (y₀ : D.atlas.manifold) (i : D.atlas.ι) (hy : y₀ ∈ range (D.atlas.ιMap i))
    (hsmall : Λ {D.atlas.immersion y₀} < ENNReal.ofReal (1 / 4)) :
    let x₀ := D.atlas.immersion y₀
    ∃ (e : Fin 2 → E) (p : E → D.atlas.manifold), Orthonormal ℝ e ∧
      ∀ τ ∈ Ioc (0 : ℝ) (1 / 128), ∃ R > 0,
      ∀ (ι : Type) [Fintype ι] (c : ι → E) (r : ℝ), 0 < r →
        (∀ j, Metric.closedBall (c j) (2 * r) ⊆ Metric.ball x₀ R) →
      ∀ κ > 0, ∀ ε > 0,
      ∀ᶠ k in atTop, ∃ G : ∀ j, ProjectedGaussSeam (S (D.diag k)) e (D.compSet i k) (c j)
        r (κ * r) ((Submodule.span ℝ (range e)).orthogonalProjectionOnto ∘ D.atlas.immersion ∘ p) τ (2 * τ),
        (∀ j, (G j).L.value ∈ Ioo τ (2 * τ) ∧ (G j).L.value < 1 / 64) ∧
        (∑ j, (G j).L.arclength (D.compSet i k ∩
          (S (D.diag k)).position ⁻¹' Metric.ball (c j) (r * (G j).u))) ≤ ENNReal.ofReal ε ∧
        (∑ j, ∑ v ∈ (G j).t, (G j).d v) ≤ ε := by
  intro x₀
  have hΛ : VagueMeasureTendsto (fun k ↦ (S (D.diag k)).curvatureEnergyMeasure) atTop Λ :=
    hsel.1.2.2.2.2.2.2.1.comp D.strictMono_diag.tendsto_atTop
  have hC3 : ∀ k j, ContDiffOn ℝ 3
      ((S (D.diag k)).position ∘ (S (D.diag k)).inverse j) ((S (D.diag k)).charts j).target :=
    fun k ↦ (hsel.1.2.2.2.1 (D.diag k)).2.2.2.2.2.1
  obtain ⟨U, t, p, T, e, P, _, _, _, ρ, _, hU, hyU, ht, hxt, _, hp, hleft, _,
    he, hspan, hproj, _, _, hρ, _, _, _, _, hball, _, hderiv, _, _, hlip, _⟩ :=
    exists_limit_plane_and_normalRetraction_patch D Λ hΛ y₀ i hy hsmall
  subst hspan
  have hs : ContDiffOn ℝ ∞ (D.atlas.immersion ∘ p) t :=
    (D.atlas.contMDiff_immersion.comp_contMDiffOn hp).contDiffOn
  have hd : HasFDerivAt (D.atlas.immersion ∘ p)
      (Submodule.span ℝ (range e)).starProjection x₀ := by
    rw [hproj, ← hderiv]
    exact ((hs.contDiffAt (ht.mem_nhds hxt)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨e, p, he, ?_⟩
  intro τ hτ
  obtain ⟨σ, hσ, hhigh⟩ := D.exists_highTilt_area_radius_of_pos i hy e he
    (r_ret := p) ((hU.eventually_mem hyU).mono hleft) hd hτ.1
  obtain ⟨_, _, hemb⟩ := D.eventually_embedded_compSet i
  refine ⟨min ρ σ, lt_min hρ hσ, ?_⟩
  intro ι hi c r hr hsub κ hκ ε hε
  have hsub' (j : ι) : Metric.closedBall (c j) (2 * r) ⊆ Metric.ball x₀ (3 * ρ) :=
    (hsub j).trans (Metric.ball_subset_ball (by linarith [min_le_left ρ σ]))
  have hU' (j : ι) : Metric.closedBall (c j) (2 * r) ⊆ D.atlas.U i :=
    (hsub' j).trans ((Metric.ball_subset_ball (by linarith)).trans (hball.trans inter_subset_right))
  have harea (j : ι) := hhigh (c j) r
    ((hsub j).trans (Metric.ball_subset_ball (min_le_right _ _)))
  have h := eventually_exists_projectedGaussSeams_of_lt (fun k ↦ S (D.diag k)) hC3 hΛ
    (comp := fun _ : ι ↦ D.compSet i) (U := fun _ ↦ D.atlas.U i)
    (fun _ ↦ he) (show τ < 2 * τ by linarith [hτ.1]) hr hκ hU'
    (fun _ ↦ hemb.mono (fun _ hk ↦ ⟨hk.1, hk.2.1⟩)) harea
    (fun _ ↦ (Submodule.span ℝ (range e)).orthogonalProjectionOnto ∘ D.atlas.immersion ∘ p)
    (fun j a ha b hb ↦ hlip a (hsub' j (Metric.ball_subset_closedBall ha))
      b (hsub' j (Metric.ball_subset_closedBall hb))) hε
  filter_upwards [h] with k hk
  obtain ⟨G, hG, _, hsG⟩ := hk
  exact ⟨G, fun j ↦ ⟨(G j).hL, (G j).hL.2.trans_le (by linarith [hτ.2])⟩, hG, hsG⟩

end Atlas

assert_no_sorry eventually_exists_singleFrame_clipped_gauss_cut_in_of_lt
assert_no_sorry eventually_exists_projectedGaussSeams_of_lt
assert_no_sorry card_eq_one_on_U_low_of_area_lower_in_of_lt
assert_no_sorry eventually_exists_singleFrame_clipped_gauss_cut_in
assert_no_sorry eventually_exists_projectedGaussSeams
assert_no_sorry card_eq_one_on_U_low_of_area_lower_in
assert_no_sorry area_trapped_under_gauss_level_le
assert_no_sorry card_eq_one_on_U_low_of_area_lower

end LeanGeometryTests.IlmanenComponentGaussSeams
