module

public import LeanGeometry.Ilmanen1995.SpatialTangentExtraction
public import LeanGeometry.Ilmanen1995.StaticShrinkerSpatialTangents
public import LeanGeometry.Ilmanen1995.StationaryConeEquality
public import LeanGeometry.Ilmanen1995.PrescribedZoomIntegralApproximants
public import LeanGeometry.Ilmanen1995.LowDefectCurvatureConcentration

/-! # Stationary tangents of the prescribed weak static limit -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Manifold MeasureTheory Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- Spatial varifold tangents of a weak static shrinker at a point
of positive area density. The joint tangent is stationary and is
radial almost everywhere. Its spatial weight is homogeneous. -/
public theorem exists_stationary_spatial_tangent_of_positive_density
    (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]
    (hW : IsWeakStaticSurfaceShrinker W)
    (y : E) (r : ℕ → ℝ) (hr : ∀ j, 0 < r j) (hzero : Tendsto r atTop (𝓝 0))
    {θ : ℝ} (hθPos : 0 < θ)
    (hθ : Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (Metric.ball y s) /
      (Real.pi*s^2)) (𝓝[>] 0) (𝓝 θ)) :
    ∃ (φ : ℕ → ℕ) (V : Measure (SurfaceVarifoldPoint E)), StrictMono φ ∧ V.Regular ∧ V ≠ 0 ∧
      VagueMeasureTendsto (fun j ↦ parabolicSurfaceVarifoldRescale y (r (φ j)) W) atTop V ∧
      IsStationarySurfaceVarifold V ∧
      (∀ R > 0, surfaceVarifoldMass V (Metric.ball 0 R) = ENNReal.ofReal ((Real.pi*θ)*R^2)) ∧
      (∀ R > 0, surfaceVarifoldMass V (Metric.closedBall 0 R) = ENNReal.ofReal ((Real.pi*θ)*R^2)) ∧
      (∀ R > 0, surfaceVarifoldMass V (Metric.sphere 0 R) = 0) ∧
      (∀ᵐ q ∂V, q.2.val q.1 = q.1) ∧
      ∀ b > 0, dilateAreaMeasure b (surfaceVarifoldMass V) = surfaceVarifoldMass V := by
  obtain ⟨φ,V,hφ,hReg,hNonzero,hV,hOpen,hClosed,hSphere⟩ :=
    exists_radon_spatial_tangent_of_positive_density W y r hr hzero hθPos hθ
  let : V.Regular := hReg
  have hS := hW.stationary_of_vague_spatialRescale y (r ∘ φ) (fun j ↦ hr (φ j))
    (hzero.comp hφ.tendsto_atTop) hV
  let c : ℝ≥0 := (Real.pi*θ).toNNReal
  have hMass (R : ℝ) (hR : 0 < R) :
      surfaceVarifoldMass V (Metric.ball 0 R) = (c : ℝ≥0∞) * ENNReal.ofReal (R^2) := by
    rw [hOpen R hR, ENNReal.ofReal_mul (mul_nonneg Real.pi_pos.le hθPos.le)]
    rfl
  have hRadial := ae_radialProjection_eq_of_stationary_ball_mass V hS c hMass
  exact ⟨φ,V,hφ,hReg,hNonzero,hV,hS,hOpen,hClosed,hSphere,hRadial,
    fun _ hb ↦ dilateAreaMeasure_eq_of_stationary_radialProjection V hS hRadial hb⟩

local notation "Plane" => ℝ × ℝ
local notation "mod" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [IsManifold mod (↑(⊤ : ℕ∞)) M] [MeasurableSpace M] [BorelSpace M]

/-- For the weak limit of the original prescribed-source blowup, every
support point and every prescribed sequence of positive spatial scales
admit a nonzero stationary joint tangent. The exact centered mass and
radial plane alignment remain linked to the actual limiting weight.
A further subsequence of the same normalized slices carries a Radon
limit of the actual squared-mean-curvature energies. -/
public theorem exists_prescribed_zoom_limit_with_stationary_spatial_tangents
    [LocallyCompactSpace M]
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
    (ν₀ : Measure M) (hν₀ : ∀ l, ν₀.restrict (a l).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (0,p l z)) (a l).target)).map (p l))
    {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ x : E, ∀ q > 0,
      ν₀ {m | ‖F (0,m) - x‖ < q} ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (y : E) (scales : ℕ → ℝ) (hpos : ∀ j, 0 < scales j)
    (hzero : Tendsto scales atTop (𝓝 0)) :
    ∃ (μ : Kernel ℝ M) (ν : ℝ → Measure E) (φ : ℕ → ℕ), IsSFiniteKernel μ ∧ μ 0 = ν₀ ∧
      (∀ s ∈ I, ∀ l, (μ s).restrict (a l).source =
        (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p l z)) (a l).target)).map (p l)) ∧
      StrictMono φ ∧
      (let m (t : ℝ) : Measure E := (μ t).map (fun x ↦ F (t,x))
       IsWeakAreaBlowupAt (Ico 0 T) m y T ν ∧
        (∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (scales (φ j)) m t)
          atTop (ν t) ∧ ν t = dilateAreaMeasure (Real.sqrt (-t)) (ν (-1)))) ∧
      ∃ (η : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono η ∧ Tendsto τ atTop (𝓝 (-1)) ∧
        (∀ j, T + (scales (φ (η j)))^2 * τ j ∈ Ioo 0 T) ∧
        ∃ (hneg : ∀ j, τ j < 0) (S : ℕ → ProperImmersedSurfaceSlice M E)
            (W : Measure (SurfaceVarifoldPoint E)),
          (∀ j, (S j).position = fun x ↦ parabolicMaterialPosition y T (scales (φ (η j))) F (τ j,x)) ∧
          (∀ j, (S j).area = parabolicMaterialMeasure T (scales (φ (η j))) (fun s ↦ μ s) (τ j)) ∧
          W.Regular ∧
          VagueMeasureTendsto
            (fun j ↦ ((S j).parabolicZoom 0 (Real.sqrt_pos.mpr (neg_pos.mpr (hneg j)))).varifold)
            atTop W ∧ surfaceVarifoldMass W = ν (-1) ∧ IsWeakStaticSurfaceShrinker W ∧
          (∀ t < 0, surfaceVarifoldMass (weakShrinkerDilatedVarifold W t) = ν t)
            ∧ (∀ R : ℝ, 0 < R → Tendsto
              (fun j ↦ ((S j).parabolicZoom 0
                (Real.sqrt_pos.mpr (neg_pos.mpr (hneg j)))).defectLIntegral 1 R) atTop (𝓝 0))
            ∧ (let S' (j : ℕ) := (S j).parabolicZoom 0
                  (Real.sqrt_pos.mpr (neg_pos.mpr (hneg j)))
               (∀ j, IsIntegralSurfaceVarifold (S' j).varifold) ∧
                 (∀ U : Set E, MeasurableSet U → IsCompact (closure U) →
                   ∃ C : ℝ≥0, ∃ B : ℝ≥0, ∀ j,
                     surfaceVarifoldMass (S' j).varifold U ≤ C ∧
                       ((S' j).localFirstVariation U).variation U ≤ B) ∧
                 (∀ x ∈ (surfaceVarifoldMass W).support, ∃ θ : ℝ,
                   (128+(‖x‖+1)^2/2)⁻¹ ≤ θ ∧ 0 < θ ∧ Tendsto
                     (fun r : ℝ ↦ (surfaceVarifoldMass W).real (Metric.ball x r) / (Real.pi * r^2))
                     (𝓝[>] 0) (𝓝 θ)
                     ∧ ∀ r : ℕ → ℝ, (∀ j, 0 < r j) → Tendsto r atTop (𝓝 0) →
                       ∃ (ψ : ℕ → ℕ) (V : Measure (SurfaceVarifoldPoint E)), StrictMono ψ ∧
                         V.Regular ∧ V ≠ 0 ∧
                         VagueMeasureTendsto (fun j ↦ parabolicSurfaceVarifoldRescale x (r (ψ j)) W)
                           atTop V ∧ IsStationarySurfaceVarifold V ∧
                         (∀ R > 0, surfaceVarifoldMass V (Metric.ball 0 R) = ENNReal.ofReal ((Real.pi*θ)*R^2)) ∧
                         (∀ R > 0, surfaceVarifoldMass V (Metric.closedBall 0 R) = ENNReal.ofReal ((Real.pi*θ)*R^2)) ∧
                         (∀ R > 0, surfaceVarifoldMass V (Metric.sphere 0 R) = 0) ∧
                         (∀ᵐ q ∂V, q.2.val q.1 = q.1) ∧
                         ∀ b > 0, dilateAreaMeasure b (surfaceVarifoldMass V) = surfaceVarifoldMass V) ∧
                 ∃ (Λ : Measure E) (κ : ℕ → ℕ), StrictMono κ ∧ Λ.Regular ∧
                   VagueMeasureTendsto (fun j ↦ (S' (κ j)).varifold) atTop W ∧
                   (∀ R : ℝ, 0 < R → Tendsto
                     (fun j ↦ (S' (κ j)).defectLIntegral 1 R) atTop (𝓝 0)) ∧
                   VagueMeasureTendsto (fun j ↦ (S' (κ j)).meanCurvatureEnergyMeasure) atTop Λ ∧
                   (∀ R : ℝ, 0 < R → ∃ D : ℝ≥0, (∀ j,
                     (S' j).meanCurvatureEnergyMeasure (Metric.ball 0 R) ≤ D) ∧
                     Λ (Metric.ball 0 R) ≤ D) ∧
                   ∀ (K : Set E), IsCompact K → ∀ ε : ℝ≥0∞, 0 < ε →
                     (largeAtomSet Λ K ε).Finite ∧
                       ((largeAtomSet Λ K ε).ncard : ℝ≥0∞)*ε ≤ Λ K) := by
  obtain ⟨μ,ν,φ,hμFin,hμ₀,hμ,hφ,hArea,η,τ,hη,hτ,hPhys,hNeg,S,W,
      hSpos,hSarea,hW,hV,hWeight,hStatic,hDilation,hDef,hLast⟩ :=
    exists_integral_approximants_of_prescribed_zoom
      hI hT hWin a hCover hChart ha p hp hInv F hFM hTrack hF hFrame hFlow
      ν₀ hν₀ hD hInitial y scales hpos hzero
  refine ⟨μ,ν,φ,hμFin,hμ₀,hμ,hφ,hArea,η,τ,hη,hτ,hPhys,hNeg,S,W,
    hSpos,hSarea,hW,hV,hWeight,hStatic,hDilation,hDef,hLast.1,hLast.2.1,?_,?_⟩
  · intro x hx
    obtain ⟨θ,hLower,hPos,hθ⟩ := hLast.2.2 x hx
    refine ⟨θ,hLower,hPos,hθ,fun r hr hzero ↦ ?_⟩
    let : W.Regular := hW
    exact exists_stationary_spatial_tangent_of_positive_density W hStatic x r hr hzero hPos hθ
  · exact exists_vague_meanCurvatureEnergy_subseq_of_vague_unit_defect _ W hV hDef

end LeanGeometry.Ilmanen1995
