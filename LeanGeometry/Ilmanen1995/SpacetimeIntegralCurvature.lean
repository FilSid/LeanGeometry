module

public import LeanGeometry.Ilmanen1995.ProperGaussianCurvature
public import LeanGeometry.Ilmanen1995.ProperAnnularRadius
public import LeanGeometry.Ilmanen1995.PreterminalImmersedSlice
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.Ring

/-! # Integral curvature on a spacetime-proper immersed flow -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Manifold MeasureTheory Topology

local notation "Plane" => ℝ × ℝ
local notation "mod" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 1800000 in
/-- Equation (11) on a closed time cylinder with proper material tracks.
Only initial area ratios at the designated center enter. The same material
Gram kernel gives both the chartwise curvature integral and its time
average. The spatial estimate constructs its own regular cuts and absorbs
only on the transition annulus, so the constant is independent of ε. -/
public theorem exists_integral_curvature_cylinder_of_spacetime_proper_mcf
    [T2Space M] [SecondCountableTopology M] [LocallyCompactSpace M]
    [IsManifold mod ∞ M] [MeasurableSpace M] [BorelSpace M]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {I : Set ℝ} (hI : IsOpen I) {t r : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2)
    (hWin : Icc 0 t ⊆ I)
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ j, (a j).source) = univ)
    (hChart : ∀ j, ContMDiffOn mod mod ∞ (a j).symm (a j).target)
    (ha : ∀ j l, ContDiffOn ℝ 2 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source)
    (p : ℕ → Plane → M) (hp : ∀ j, Measurable (p j)) (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (F : ℝ × M → E) (hFM : Measurable F)
    (hTrack : ∀ b ∈ Icc 0 t, IsProperMap (fun q : Icc (0 : ℝ) b × M ↦ (q.1, F (q.1, q.2))))
    (hF : ∀ l, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) (I ×ˢ (a l).target))
    (hSpace : ∀ s ∈ Icc 0 t, ContMDiff mod 𝓘(ℝ, E) ∞ (fun x ↦ F (s,x)))
    (hFrame : ∀ l z, z ∈ I ×ˢ (a l).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (0,frame i)))
    (hFlow : ∀ l z, z ∈ Icc 0 t ×ˢ (a l).target →
      fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (1,0) =
        chartMeanCurvatureVector (fun w ↦ F (z.1,p l w)) frame z.2)
    (ν₀ : Measure M) (hν₀ : ∀ l, ν₀.restrict (a l).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (0,p l z)) (a l).target)).map (p l))
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, ν₀ {x | ‖F (0,x) - y‖ < q} ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (hFiniteGenus : materialTwiceCappedGenus ∞ (univ : Set M) ≠ ⊤) :
    let g : ℝ := ((materialTwiceCappedGenus ∞ (univ : Set M)).toNat : ℝ) / 2
    ∃ (μ : Kernel ℝ M) (A₂ : ℝ × M → ℝ), IsSFiniteKernel μ ∧ μ 0 = ν₀ ∧
      (∀ s ∈ I, ∀ i, (μ s).restrict (a i).source =
        (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p i z)) (a i).target)).map (p i)) ∧
      (∀ i s z, s ∈ I → z ∈ (a i).target →
        A₂ (s,p i z) = chartSecondFundamentalSq (fun w ↦ F (s,p i w)) (Module.Basis.finTwoProd ℝ) z) ∧
      (let A (s : ℝ) := ∫ x in {x | ‖F (s,x)-y‖ < r}, A₂ (s,x) ∂(μ s)
       let energy := ∫ z in {z | z.1 ∈ Ioc (t-r^2) t ∧ F z ∈ Metric.ball y r},
         A₂ z ∂((volume : Measure ℝ) ⊗ₘ μ)
       IntervalIntegrable A volume (t-r^2) t ∧
       (∫ s in (t-r^2)..t, A s) = energy ∧
       (r^2)⁻¹ * energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D ∧
       ∀ ε > 0, (1-ε) * ((r^2)⁻¹ * energy) ≤ 8 * Real.pi * g + integralCurvatureConstant * D / ε) := by
  classical
  intro g
  let : Nonempty M := ⟨p 0 0⟩
  obtain ⟨μ,A₂,H,N,hμFin,hμ₀,hμ,hAChart,hHN,_,hBounds⟩ :=
    exists_gaussian_curvature_cylinder_with_regular_fields hI hr hTime hWin a hCover hChart ha
      p hp hInv F hFM hTrack hF hFrame hFlow ν₀ hν₀ y hD hInitial
  obtain ⟨_,_,_,_,hAt,hAEq,_,_,hCylinder⟩ := hBounds
  let : IsSFiniteKernel μ := hμFin
  have hGaussGenus : materialTwiceCappedGenus ∞ (univ : Set M) ≤
      ((materialTwiceCappedGenus ∞ (univ : Set M)).toNat : ℕ∞) :=
    (ENat.natCast_toNat hFiniteGenus).ge
  have hSlice (s : ℝ) (hs : s ∈ Icc (t-r^2) t) :
      (∫ x in {x | ‖F (s,x)-y‖ < r}, A₂ (s,x) ∂(μ s)) ≤
        (∫ x in {x | ‖F (s,x)-y‖ < 2*r}, ‖H (s,x)‖ ^ 2 ∂(μ s)) +
          8 * Real.pi * g + 24 * (r^2)⁻¹ * (μ s).real {x | ‖F (s,x)-y‖ < 2*r} := by
    have hsJ : s ∈ Icc (0 : ℝ) t := ⟨hTime.trans hs.1,hs.2⟩
    have hsI : s ∈ I := hWin hsJ
    let S := immersedSliceOfTrackAt hI hsI hsJ.1 a hCover hChart p hp hInv ha F
      (hTrack s hsJ) hF hFrame (fun u ↦ μ u) hμ
    have hReg : ContMDiff mod 𝓘(ℝ, E) ∞ S.position := hSpace s hsJ
    have hSmooth (i : ℕ) : ContDiffOn ℝ 3 (S.position ∘ S.inverse i) (S.charts i).target := by
      have hd := (hReg.comp_contMDiffOn (S.chartSmooth i)).of_le (by simp : (3 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      exact hd.contDiffOn.congr (fun _ hz ↦ congrArg S.position (S.inverse_eq i hz))
    have hActual (x : M) : A₂ (s,x) = S.secondFundamentalSq x ∧ H (s,x) = S.meanCurvature x := by
      let i := (S.cover x).choose
      have hx : x ∈ (a i).source := (S.cover x).choose_spec
      have hz := (a i).map_source hx
      have hA := hAChart i s (a i x) hsI hz
      have hV := (hHN i s (a i x) hsJ hz).1
      rw [hInv i hz, (a i).left_inv hx] at hA hV
      exact ⟨hA,hV⟩
    have hBall (q : ℝ) : S.position ⁻¹' Metric.ball y q = {x | ‖F (s,x)-y‖ < q} := by
      ext x
      simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, Set.mem_ofPred_eq]
      rfl
    have hBound := S.annular_curvatureEstimate_radius y (n := ∞) (by simp)
      hSmooth hReg hGaussGenus hr
    have hg : 4 * Real.pi * ((materialTwiceCappedGenus ∞ (univ : Set M)).toNat : ℝ) =
        8 * Real.pi * g := by dsimp [g]; ring
    rw [hBall, hBall, hg, inv_pow] at hBound
    simp only [show ∀ x, A₂ (s,x) = S.secondFundamentalSq x from fun x ↦ (hActual x).1,
      show ∀ x, H (s,x) = S.meanCurvature x from fun x ↦ (hActual x).2]
    exact hBound
  obtain ⟨hStrong,hPrinted⟩ := hCylinder hSlice
  refine ⟨μ,A₂,hμFin,hμ₀,hμ,hAChart,hAt,hAEq,?_,?_⟩
  · rwa [← hAEq]
  · rw [← hAEq]
    exact hPrinted (div_nonneg (Nat.cast_nonneg ((materialTwiceCappedGenus ∞ (univ : Set M)).toNat)) (by norm_num))

end LeanGeometry.Ilmanen1995
