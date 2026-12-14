module

import LeanGeometry

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory Set
open scoped ContDiff ENNReal Manifold MeasureTheory Topology

local notation "Plane" => ℝ × ℝ
local notation "mod" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold mod ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

example
    [LocallyCompactSpace M] [SecondCountableTopology E]
    {I : Set ℝ} (hI : IsOpen I) {T : ℝ} (hT : 0 < T) (hWin : Ico 0 T ⊆ I)
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ j, (a j).source) = univ)
    (hChart : ∀ j, ContMDiffOn mod mod ∞ (a j).symm (a j).target)
    (ha : ∀ j l, ContDiffOn ℝ 2 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source)
    (p : ℕ → Plane → M) (hp : ∀ j, Measurable (p j))
    (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (F : ℝ × M → E) (hFM : Measurable F)
    (hTrack : ∀ b ∈ Ico 0 T, IsProperMap (fun q : Icc (0 : ℝ) b × M ↦ (q.1, F (q.1, q.2))))
    (hF : ∀ l, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) (I ×ˢ (a l).target))
    (hFrame : ∀ l z, z ∈ I ×ˢ (a l).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (0,frame i)))
    (hFlow : ∀ l z, z ∈ Ico 0 T ×ˢ (a l).target →
      fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (1,0) =
        chartMeanCurvatureVector (fun w ↦ F (z.1,p l w)) frame z.2)
    (μ : ℝ → Measure M) (hμ : ∀ s ∈ Ico 0 T, ∀ l, (μ s).restrict (a l).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p l z)) (a l).target)).map (p l))
    {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ x : E, ∀ q > 0,
      μ 0 {m | ‖F (0,m) - x‖ < q} ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (y : E) {ν : ℝ → Measure E}
    (hWeak : IsWeakAreaBlowupAt (Ico 0 T) (fun t ↦ (μ t).map (fun x ↦ F (t,x))) y T ν) :
    ∃ W : Measure (SurfaceVarifoldPoint E), W.Regular ∧ IsWeakStaticSurfaceShrinker W ∧
      surfaceVarifoldMass W = ν (-1) ∧ ∀ t < 0,
        ν t = dilateAreaMeasure (Real.sqrt (-t)) (ν (-1)) ∧
        surfaceVarifoldMass (weakShrinkerDilatedVarifold W t) = ν t :=
  IsWeakAreaBlowupAt.exists_radon_weakStaticSurfaceShrinker
    hI hT hWin a hCover hChart ha p hp hInv F hFM hTrack hF hFrame hFlow
    μ hμ hD hInitial y hWeak

example
    [LocallyCompactSpace M] [SecondCountableTopology E]
    {I : Set ℝ} (hI : IsOpen I) {T : ℝ} (hT : 0 < T) (hWin : Ico 0 T ⊆ I)
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ j, (a j).source) = univ)
    (hChart : ∀ j, ContMDiffOn mod mod ∞ (a j).symm (a j).target)
    (ha : ∀ j l, ContDiffOn ℝ 2 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source)
    (p : ℕ → Plane → M) (hp : ∀ j, Measurable (p j))
    (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (F : ℝ × M → E) (hFM : Measurable F)
    (hTrack : ∀ b ∈ Ico 0 T, IsProperMap (fun q : Icc (0 : ℝ) b × M ↦ (q.1, F (q.1, q.2))))
    (hF : ∀ l, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) (I ×ˢ (a l).target))
    (hSmooth : ∀ s ∈ Ico 0 T, ContMDiff mod 𝓘(ℝ, E) ∞ (fun x ↦ F (s,x)))
    (hFrame : ∀ l z, z ∈ I ×ˢ (a l).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (0,frame i)))
    (hFlow : ∀ l z, z ∈ Ico 0 T ×ˢ (a l).target →
      fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (1,0) =
        chartMeanCurvatureVector (fun w ↦ F (z.1,p l w)) frame z.2)
    (μ : ℝ → Measure M) (hμ : ∀ s ∈ Ico 0 T, ∀ l, (μ s).restrict (a l).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p l z)) (a l).target)).map (p l))
    {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ x : E, ∀ q > 0,
      μ 0 {m | ‖F (0,m) - x‖ < q} ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (y : E) {ν : ℝ → Measure E}
    (scales : ℕ → ℝ) (hpos : ∀ j, 0 < scales j) (hzero : Tendsto scales atTop (𝓝 0))
    (hν : ∀ t < 0, (ν t).Regular ∧ IsFiniteMeasureOnCompacts (ν t) ∧
      (∀ᶠ j in atTop, T + scales j ^ 2 * t ∈ Ico 0 T) ∧
      VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (scales j)
        (fun s ↦ (μ s).map (fun x ↦ F (s,x))) t) atTop (ν t)) :
    let C := gaussianBallGrowthConstant * D
    ∃ (W : Measure (SurfaceVarifoldPoint E)) (ΛH ΛA : Measure E)
      (σ : ℕ → ℕ) (τ : ℕ → ℝ) (U : ℕ → ProperImmersedSurfaceSlice M E),
      StrictMono σ ∧
      let k := scales ∘ σ
      W.Regular ∧ IsWeakStaticSurfaceShrinker W ∧ surfaceVarifoldMass W = ν (-1) ∧
      (∀ t < 0, ν t = dilateAreaMeasure (Real.sqrt (-t)) (ν (-1)) ∧
        surfaceVarifoldMass (weakShrinkerDilatedVarifold W t) = ν t ∧
        VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k j)
          (fun s ↦ (μ s).map (fun x ↦ F (s,x))) t) atTop (ν t)) ∧
      (∀ j, 0 < k j) ∧ Tendsto k atTop (𝓝 0) ∧ Tendsto τ atTop (𝓝 (-1)) ∧
      (∀ j, τ j < 0 ∧ T + k j ^ 2 * τ j ∈ Ioo 0 T ∧
        (U j).position = (fun x ↦ (Real.sqrt (-τ j))⁻¹ •
          (parabolicMaterialPosition y T (k j) F (τ j,x))) ∧
        (U j).area = ENNReal.ofReal ((Real.sqrt (-τ j))⁻¹ ^ 2) •
          parabolicMaterialMeasure T (k j) μ (τ j)) ∧
      VagueMeasureTendsto (fun j ↦ (U j).varifold) atTop W ∧
      (∀ R : ℝ, 0 < R → Tendsto (fun j ↦ (U j).defectLIntegral 1 R) atTop (𝓝 0)) ∧
      ΛH.Regular ∧ ΛA.Regular ∧
      VagueMeasureTendsto (fun j ↦ (U j).meanCurvatureEnergyMeasure) atTop ΛH ∧
      VagueMeasureTendsto (fun j ↦ (U j).curvatureEnergyMeasure) atTop ΛA ∧
      (∀ R : ℝ, 0 ≤ R → ΛA (Metric.closedBall 0 R) ≤
        ENNReal.ofReal ((4*Real.pi*(G:ℝ)+96*C)+(18*C)*R^2)) ∧
      (∀ R ε : ℝ, 0 ≤ R → 0 < ε →
        (largeAtomSet ΛA (Metric.closedBall 0 R) (ENNReal.ofReal ε)).Finite ∧
        ((largeAtomSet ΛA (Metric.closedBall 0 R) (ENNReal.ofReal ε)).ncard : ℝ)*ε ≤
          (4*Real.pi*(G:ℝ)+96*C)+(18*C)*R^2) ∧
      ∀ x ∈ (ν (-1)).support, ∀ ε : ℝ≥0∞, ΛA {x} < ε →
        ∀ δ a b : ℝ, 0 < δ → 0 < a → a < b → 2 * Real.sqrt (b^2+2*δ*b) < 1 →
          HasSelectedGaussProjectionCovers U ΛA C x ε δ a b :=
  exists_concentrating_slices_with_projection_covers_of_convergent_zoom
    hI hT hWin a hCover hChart ha p hp hInv F hFM hTrack hF hSmooth hFrame hFlow
    μ hμ hD hInitial hG y scales hpos hzero hν

end LeanGeometry.Ilmanen1995

section IlmanenEmbeddedSheetContact

open LeanGeometry.Ilmanen1995 Filter Function MeasureTheory Set Topology
open scoped symmDiff

variable {E V M ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [TopologicalSpace M]
  {l : Filter ι} [l.NeBot] (μ : Measure E) [μ.IsOpenPosMeasure]
  {U A B : Set E} (hU : IsPreconnected U)
  {η : ι → M → E} {a b : ι → Set M} {P Q : ι → Set E}
  (hdisks : ∀ᶠ k in l, Continuous (η k) ∧ Injective (η k) ∧
    IsConnected (a k) ∧ IsConnected (b k) ∧ Disjoint (a k) (b k) ∧
    η k '' a k = U ∩ frontier (P k) ∧ η k '' b k = U ∩ frontier (Q k))
  (hP : Tendsto (fun k ↦ μ (U ∩ (A ∆ P k))) l (𝓝 0))
  (hQ : Tendsto (fun k ↦ μ (U ∩ (B ∆ Q k))) l (𝓝 0))

include hU hdisks hP hQ

example (ho : IsOpen U) (hb : IsOpen B) (hr : interior (closure B) = B) :
    ∃ i j, U ∩ interior (sheetSide A i) ⊆ interior (sheetSide B j) := by
  obtain ⟨i, j, hnull⟩ := exists_null_sheetSide_inter_of_embedded_disk_limits μ hU hdisks hP hQ
  exact ⟨i, !j, sheetSide_subset_of_null_inter ho hb hr hnull⟩

example [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ V + 1 = Module.finrank ℝ E)
    {X : V → E} {x : V} {φ ψ : E → ℝ} (hx : U ∈ 𝓝 (X x))
    (hA : ∀ᶠ y in 𝓝 (X x), y ∈ A ↔ φ y < 0)
    (hB : ∀ᶠ y in 𝓝 (X x), y ∈ B ↔ ψ y < 0)
    (hφ : ContDiffAt ℝ 1 φ (X x)) (hψ : ContDiffAt ℝ 1 ψ (X x))
    (hφreg : fderiv ℝ φ (X x) ≠ 0) (hψreg : fderiv ℝ ψ (X x) ≠ 0)
    (hX : DifferentiableAt ℝ X x) (hImm : Injective (fderiv ℝ X x))
    (hSheet : ∀ᶠ w in 𝓝 x, φ (X w) = 0) (hMeet : ψ (X x) = 0) :
    LinearMap.range (fderiv ℝ X x).toLinearMap = LinearMap.ker (fderiv ℝ ψ (X x)).toLinearMap :=
  tangent_eq_of_embedded_disk_limits μ hU hdisks hP hQ hdim hx hA hB hφ hψ hφreg hψreg
    hX hImm hSheet hMeet

end IlmanenEmbeddedSheetContact

section IlmanenWeakShrinkerPointRemoval

open LeanGeometry.Ilmanen1995 Filter Function MeasureTheory Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W] (q : E)
  {U : Set E} {D : ℝ}

example
    (hMass : ∀ᶠ r in 𝓝[>] (0 : ℝ), (surfaceVarifoldMass W).real (ball q r) ≤ D * r ^ 2)
    (hAway : ∀ X : E → E, ContDiff ℝ 1 X → HasCompactSupport X → tsupport X ⊆ U \ {q} →
      surfaceVarifoldFirstVariation W X = (1 / 2 : ℝ) * ∫ z, surfaceVarifoldDriftTest X z ∂W)
    {Y : E → E} (hY : ContDiff ℝ 1 Y) (hK : HasCompactSupport Y) (hU : tsupport Y ⊆ U) :
    surfaceVarifoldFirstVariation W Y = (1 / 2 : ℝ) * ∫ z, surfaceVarifoldDriftTest Y z ∂W :=
  surfaceVarifoldFirstVariation_eq_half_drift_of_punctured W q hMass hAway hY hK hU

example {V : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts V]
    (hV : IsWeakStaticSurfaceShrinker V)
    (hDom : ∀ᶠ r in 𝓝[>] (0 : ℝ), surfaceVarifoldMass W (ball q r) ≤ surfaceVarifoldMass V (ball q r))
    (hAway : ∀ X : E → E, ContDiff ℝ 1 X → HasCompactSupport X → tsupport X ⊆ U \ {q} →
      surfaceVarifoldFirstVariation W X = (1 / 2 : ℝ) * ∫ z, surfaceVarifoldDriftTest X z ∂W)
    {Y : E → E} (hY : ContDiff ℝ 1 Y) (hK : HasCompactSupport Y) (hU : tsupport Y ⊆ U) :
    surfaceVarifoldFirstVariation W Y = (1 / 2 : ℝ) * ∫ z, surfaceVarifoldDriftTest Y z ∂W :=
  surfaceVarifoldFirstVariation_eq_half_drift_of_dominated_sheet W q hV hDom hAway hY hK hU

example
    (hMass : ∀ᶠ r in 𝓝[>] (0 : ℝ), (surfaceVarifoldMass W).real (ball q r) ≤ D * r ^ 2)
    (hAway : ∀ X : E → E, ContDiff ℝ 1 X → HasCompactSupport X → q ∉ tsupport X →
      surfaceVarifoldFirstVariation W X = (1 / 2 : ℝ) * ∫ z, surfaceVarifoldDriftTest X z ∂W) :
    IsWeakStaticSurfaceShrinker W :=
  isWeakStaticSurfaceShrinker_of_punctured W q hMass hAway

end IlmanenWeakShrinkerPointRemoval

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology Interval

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
  [MeasurableSpace M] [BorelSpace M] {I : Set ℝ}

variable [MeasurableSpace E] [BorelSpace E]

example
    (F : ℝ × M → E) (hI : IsOpen I)
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ))
    (hImm : ∀ s ∈ I, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    {t r : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2) (hWin : Icc 0 t ⊆ I)
    (hProper : IsProperMap (fun q : Icc (0 : ℝ) t × M ↦ F (q.1,q.2)))
    (hFlow : ∀ s ∈ Icc 0 t, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (hGenus : materialTwiceCappedGenus ∞ (univ : Set M) ≠ ⊤) :
    let g : ℝ := ((materialTwiceCappedGenus ∞ (univ : Set M)).toNat : ℝ) / 2
    let A := smoothFlowBallEnergy F hF y r
    let energy := (r^2)⁻¹ * (∫ s in (t-r^2)..t, A s)
    IntervalIntegrable A volume (t-r^2) t ∧
      energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D ∧
      ∀ ε > 0, (1-ε) * energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D / ε :=
  integral_curvature_of_smooth_proper_flow F hI hF hImm hr hTime hWin hProper hFlow y hD hInitial hGenus

example [CompactSpace M]
    (F : ℝ × M → E) (hI : IsOpen I)
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ))
    (hImm : ∀ s ∈ I, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    {t r : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2) (hWin : Icc 0 t ⊆ I)
    (hFlow : ∀ s ∈ Icc 0 t, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (hGenus : materialTwiceCappedGenus ∞ (univ : Set M) ≠ ⊤) :
    let g : ℝ := ((materialTwiceCappedGenus ∞ (univ : Set M)).toNat : ℝ) / 2
    let A := smoothFlowBallEnergy F hF y r
    let energy := (r^2)⁻¹ * (∫ s in (t-r^2)..t, A s)
    IntervalIntegrable A volume (t-r^2) t ∧
      energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D ∧
      ∀ ε > 0, (1-ε) * energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D / ε :=
  integral_curvature_of_compact_flow F hI hF hImm hr hTime hWin hFlow y hD hInitial hGenus

example
    (F : ℝ × M → E) (hI : IsOpen I)
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ))
    (hImm : ∀ s ∈ I, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    {t r : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2) (hWin : Icc 0 t ⊆ I)
    (hSlice : ∀ s ∈ Icc 0 t, IsProperMap (fun x ↦ F (s,x)))
    (hAnn : ∀ s ∈ Icc 0 t, ∀ R ≥ 0, ∃ δ > 0, ∃ C ≥ 0, ∀ u ∈ Icc 0 t, |u - s| ≤ δ →
      ∀ x, ‖F (u,x)‖ ∈ Icc R (R + 1) →
        ‖materialImmersionMeanCurvature (fun w ↦ F (u,w)) x‖ ≤ C)
    (hFlow : ∀ s ∈ Icc 0 t, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (hGenus : materialTwiceCappedGenus ∞ (univ : Set M) ≠ ⊤) :
    let g : ℝ := ((materialTwiceCappedGenus ∞ (univ : Set M)).toNat : ℝ) / 2
    let A := smoothFlowBallEnergy F hF y r
    let energy := (r^2)⁻¹ * (∫ s in (t-r^2)..t, A s)
    IntervalIntegrable A volume (t-r^2) t ∧
      energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D ∧
      ∀ ε > 0, (1-ε) * energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D / ε := by
  have ht : 0 < t := (sq_pos_of_pos hr).trans_le (sub_nonneg.mp hTime)
  have hProper := isProperMap_closed_flow_window_of_annular_meanCurvature
    F hF ht hWin hFlow hSlice hAnn
  exact integral_curvature_of_smooth_proper_flow F hI hF hImm hr hTime hWin
    hProper hFlow y hD hInitial hGenus

example [IsEmpty M] (F : ℝ × M → E)
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ)) (y : E) (r s : ℝ) :
    smoothFlowArea F hF s = 0 ∧ smoothFlowBallEnergy F hF y r s = 0 := by
  have h := Measure.eq_zero_of_isEmpty (smoothFlowArea F hF s)
  exact ⟨h, by simp [smoothFlowBallEnergy,h]⟩

end LeanGeometry.Ilmanen1995
