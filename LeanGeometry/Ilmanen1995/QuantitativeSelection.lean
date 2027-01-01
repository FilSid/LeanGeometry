module

public import LeanGeometry.Ilmanen1995.QuantitativeBalls
public import LeanGeometry.Ilmanen1995.SelectedHalfBall
public import LeanGeometry.Ilmanen1995.Theorem1Degrees
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A common threshold for the regular and punctured-ball estimates

All constants are chosen before the flow. The threshold comes from the
enlarged numerical bound D' while the density, disk count, and annular
length use the supplied area bound D.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold
local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

universe uE uM

section

variable {M E X : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The half-ball conclusion before identifying any filled point. -/
@[expose] public def HasPuncturedBallEstimates (A : EmbeddedShrinkerChartAtlas E)
    (Λ : Measure E) (D C₁ e : ℝ) : Prop :=
  ∀ ε ∈ Ioc 0 e, ∀ (q : E), ∀ R > 0, ∀ r ∈ Ioc 0 (ε/R),
    ball q r ⊆ ball 0 R → Λ (ball q r \ {q}) < ENNReal.ofReal (ε^2) →
    ∀ x ∈ A.immersion ⁻¹' (ball q (r/2) \ {q}), ∀ U : Opens A.manifold,
      (U : Set A.manifold) = connectedComponentIn (A.immersion ⁻¹' (ball q (r/2) \ {q})) x →
      A.HasHalfBallComponent q r (sliceLengthFactor D) C₁ ε U

/-- The actual selected slices, varifold, curvature measure and atlas,
with one threshold for both parts of the construction. -/
@[expose] public def HasQuantitativeSelection (F : ℝ × M → E) (μ : ℝ → Measure M)
    (y : E) (T D D' C₁ C₂ : ℝ) (G : ℕ) (k t : ℕ → ℝ) (ν : ℝ → Measure E)
    (Q : Set E) (θ : E → ℝ) (f : X → E) (A : EmbeddedShrinkerChartAtlas E)
    (i : A.manifold → X) : Prop :=
  let m := fun s ↦ (μ s).map (fun x ↦ F (s, x))
  let C := gaussianBallGrowthConstant * D'
  let B := fun R ↦ (4 * Real.pi * (G : ℝ) + 96 * C) + (18 * C) * R ^ 2
  let e := branchedConcentrationThreshold D'
  ∃ (W : Measure (SurfaceVarifoldPoint E)) (Z : Set E) (τ : Z → SurfacePlane E)
      (P : ℝ → E → SurfacePlane E) (d : ℝ) (Λ : Measure E)
      (S : ℕ → ProperImmersedSurfaceSlice M E),
    d ∈ Icc 0 D ∧ HasIntegralGaussianBlowup m y T ν W Z θ τ P d ∧ Λ.Regular ∧
    HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B ∧
    HasCurvatureConcentrationSet S Λ (ν (-1)).support Q e B ∧
    HasSelectedAtlas S W ν θ Q A ∧
    HasRegularBallEstimates S W Λ (ν (-1)) Q θ f A D e ∧
    HasPuncturedBallEstimates A Λ D C₁ e ∧
    HasExceptionalBallEstimates A Λ Q f i D C₂ e

end

set_option maxHeartbeats 1600000 in
/-- Choose the constants in advance, independently of a particular
selection and of the ambient dimension. -/
public theorem exists_quantitative_threshold {D : ℝ} (hD : 0 ≤ D) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ δ > (0 : ℝ),
    let D' := thresholdParameter D δ
    branchedConcentrationThreshold D' ∈ Ioc 0 (windowTolerance D) ∧
    ∀ {M : Type uM} {E : Type uE} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (_hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (_hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s, x)))
    (_hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    (y : E)
    (_hSix : ∀ z : E, ∀ q > 0,
      (∫⁻ w in ball z q, (Nat.card ↥((fun x ↦ F (0, x)) ⁻¹' {w}) : ℝ≥0∞) ∂μHE[2]) ≤
        ENNReal.ofReal (D * Real.pi * q ^ 2))
    (_hT : 0 < T) {G : ℕ} {k t : ℕ → ℝ} {ν : ℝ → Measure E}
    {Q : Set E} {θ : E → ℝ} {X : Type uE} [TopologicalSpace X] [ChartedSpace ℂ X]
    {f : X → E} {A : EmbeddedShrinkerChartAtlas E} {U : Opens X}
    (b : A.manifold ≃ₜ U), (U : Set X) = f ⁻¹' Qᶜ → (∀ z, f (b z).val = A.immersion z) →
    IsBranchedShrinkerParametrization ν Q f →
    (∀ z ∈ (ν (-1)).support \ Q, (Nat.card (f ⁻¹' {z}) : ℝ) = θ z) →
    (∀ q ∈ Q, ∃ r > 0, ∀ ρ ∈ Ioc 0 r, HasAnnularMassAt (ν (-1)) f q ρ) →
    HasGraphDiskSelection F (smoothFlowArea F hF) y T D' G k t ν Q θ f A →
    HasQuantitativeSelection F (smoothFlowArea F hF) y T D D' C₁ C₂ G k t ν Q θ f A
      (fun z ↦ (b z).val) := by
  obtain ⟨C₁,hC₁,a,ha,hball⟩ := exists_uniform_half_ball.{uE,0} D
  obtain ⟨C₂,hC₂,c,hc,hfilled⟩ := exists_uniform_filled_half_ball.{uE,0,uE} D
  let δ := min (windowTolerance D) (min a c)
  have hδ : 0 < δ := lt_min (windowTolerance_pos D) (lt_min ha hc)
  let L := thresholdParameter D δ
  have hL : 0 ≤ L := hD.trans (le_max_left ..)
  have htol := branchedConcentrationThreshold_le_tolerance D hδ
  refine ⟨C₁,hC₁,C₂,hC₂,δ,hδ,⟨branchedConcentrationThreshold_pos L,
    htol.trans (min_le_left ..)⟩,?_⟩
  intro M E _ _ _ _ _ _ _ _ _ _ _ _ _ F T hF hImm hProper hFlow y hSix hT G k t ν Q θ
    X _ _ f A U b hw hb hf hθ hends hG
  obtain ⟨W,Z,τ,P,d,Λ,S,hdd,hi,hreg,hsel,hQ,hA,_⟩ := hG
  have hd := HasIntegralGaussianBlowup.density_le_of_counted_area
    F hF hImm hProper hFlow y hD hSix hT hi
  let _ : W.Regular := hi.2.1
  let _ : Λ.Regular := hreg
  refine ⟨W,Z,τ,P,d,Λ,S,⟨hdd.1,hd⟩,hi,hreg,hsel,hQ,hA,?_,?_⟩
  · intro ε hε p hp R hR r hr hbr hm
    have havoid : ball p r ⊆ Qᶜ := by
      intro z hz hq
      rw [hQ.1] at hq
      exact hm.not_ge ((ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.1.le hε.2 2)).trans
        (le_trans hq (measure_mono (singleton_subset_iff.mpr hz))))
    obtain ⟨n,hn,hn',s,hs,V,he,hc',hsum,hv,hV⟩ := hi.window_graph_disks hsel hd
      ⟨hε.1,hε.2.trans (htol.trans (min_le_left ..))⟩ hp hR hr hbr hm
    refine ⟨havoid,n,hn,hn',s,hs,V,he,hc',hsum,hv,?_⟩
    have hr' := hr.1
    exact hv.atlas_disks hV hi.2.2.2.2.1 hi.2.2.2.1 hf.range_eq hθ b.toEquiv hw hb hr'
      (by linarith [hs.1]) (by linarith [hs.2])
      ((ball_subset_ball (by linarith [hs.2])).trans havoid)
  obtain ⟨M₀,t₀,hT₂,hSC,c₀,hM₀,m₀,hB₀,hn₀,u,H,rfl,_⟩ := hA
  have hC : 0 ≤ gaussianBallGrowthConstant * L := by
    unfold gaussianBallGrowthConstant
    positivity
  have hs := HasGaussianBlowupSelection.pullback u hsel hi.2.2.2.1 hC
  have hq := HasCurvatureConcentrationSet.pullback u hQ
  have hey := htol.trans (min_le_right (windowTolerance D) (min a c))
  constructor
  · intro ε hε q R hR r hr hbr hm
    exact hball H hi hs hd hq hε (hε.2.trans (hey.trans (min_le_left ..))) hR hr hbr hm
  · intro ε hε q hq' R hR r hr hbr hm
    exact hfilled H hi hs hd hq hε (hε.2.trans (hey.trans (min_le_right ..))) hR hr hbr hm hq'
      hf (hends q hq') U b hw hb

end LeanGeometry.Ilmanen1995
