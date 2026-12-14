module

public import LeanGeometry.Ilmanen1995.PrescribedZoomAreaLimits
public import LeanGeometry.Ilmanen1995.PreterminalImmersedSlice
public import LeanGeometry.Ilmanen1995.NormalizedLowDefectSlices
public import LeanGeometry.Ilmanen1995.WeakDilationBrakke

/-! # A static Radon limit with the weight of the prescribed area blowup -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Manifold MeasureTheory Topology

local notation "Plane" => ℝ × ℝ
local notation "mod" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold mod ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1600000 in
/-- The normalized low-defect slices of the prescribed-source blowup have
an actual position–plane Radon subsequential limit with the canonical
area weight. This limit has the static weak shrinker equation on the
joint carrier, with unit-time squared defect tending to zero. -/
public theorem exists_radon_weakStaticSurfaceShrinker_of_prescribed_zoom_with_unit_defect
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
                (Real.sqrt_pos.mpr (neg_pos.mpr (hneg j)))).defectLIntegral 1 R) atTop (𝓝 0)) := by
  obtain ⟨μ,H,N,hμFin,hμ₀,hμ,hHN,_,_,_,_,ν,φ,hφ,hWeak,hAll,η,τ,hη,hτ,hτL,hPhys,hDef,hMass⟩ :=
    exists_selfSimilar_areaBlowup_and_lowDefect_slices_of_spacetime_proper_mcf
      hI hT hWin a hCover hChart ha p hp hInv F hFM hTrack hF hFrame hFlow
      ν₀ hν₀ hD hInitial y scales hpos hzero
  obtain ⟨n,hn⟩ := eventually_atTop.mp hPhys
  let shift (j : ℕ) := j+n
  have hshift : StrictMono shift := fun i j hij ↦ Nat.add_lt_add_right hij n
  have hshiftL : Tendsto shift atTop atTop := hshift.tendsto_atTop
  let t (j : ℕ) := τ (shift j)
  let k (j : ℕ) := scales (φ (η (shift j)))
  let s (j : ℕ) := T + k j ^ 2 * t j
  have hs (j : ℕ) : s j ∈ Ioo 0 T :=
    hn (shift j) (by dsimp only [shift]; omega)
  have ht (j : ℕ) : t j < 0 := (hτ (shift j)).2.trans_lt (by norm_num)
  let S₀ (j : ℕ) := preterminalImmersedSlice hI hWin a hCover hChart p hp hInv ha F
    hTrack hF hFrame (fun s ↦ μ s) hμ (show s j ∈ Ico 0 T from ⟨(hs j).1.le,(hs j).2⟩)
  let S (j : ℕ) := (S₀ j).parabolicZoom y (hpos (φ (η (shift j))))
  let δ (w : ℝ × M) := ‖H w + (2*(T-w.1))⁻¹ • N w‖^2
  have hDef' (R : ℝ) (_ : 0 < R) :
      Tendsto (fun j ↦ (S j).defectLIntegral (-t j) R) atTop (𝓝 0) := by
    refine ((hDef R).comp hshiftL).congr' (.of_forall fun j ↦ ?_)
    symm
    change (S j).defectLIntegral (-t j) R =
      ∫⁻ x in {x | parabolicMaterialPosition y T (k j) F (t j,x) ∈ Metric.ball 0 R},
        ENNReal.ofReal (parabolicMaterialSquaredDefect T (k j) δ (t j,x))
          ∂(parabolicMaterialMeasure T (k j) (fun t ↦ μ t) (t j))
    apply (S₀ j).defectLIntegral_parabolicZoom y T (hpos (φ (η (shift j))))
      (t j) R F (fun t ↦ μ t) δ rfl rfl
    intro i z hz
    have hz' : z ∈ (a i).target := hz
    obtain ⟨hH,hN⟩ := hHN i (s j) z ⟨(hs j).1.le,(hs j).2⟩ hz'
    change δ (s j,p i z) =
      ‖chartShrinkerResidual (T - s j) (fun w ↦ F (s j,p i w)) frame y z‖ ^ 2
    unfold δ chartShrinkerResidual
    rw [hH,hN]
  have hArea (j : ℕ) :
      (S j).area.map (S j).position =
        parabolicAreaFlowRescale y T (k j) (fun t ↦ (μ t).map (fun x ↦ F (t,x))) (t j) := by
    exact map_parabolicMaterialPosition y T (k j) (t j) F hFM (fun t ↦ μ t)
  have hNorm : VagueMeasureTendsto (fun j ↦ normalizedNegativeArea
      (fun _ ↦ (S j).area.map (S j).position) (-(-t j))) atTop (ν (-1)) := by
    have hEq (j : ℕ) : normalizedNegativeArea (fun _ ↦ (S j).area.map (S j).position) (-(-t j)) =
        normalizedNegativeArea (parabolicAreaFlowRescale y T (k j)
          (fun t ↦ (μ t).map (fun x ↦ F (t,x)))) (t j) := by
      rw [neg_neg]
      unfold normalizedNegativeArea
      rw [hArea]
    simp_rw [hEq]
    exact hMass.comp hshiftL
  have hRegular : (ν (-1)).Regular := by
    obtain ⟨_,_,_,h⟩ := hWeak
    exact (h (-1) (by norm_num)).1
  have hNegTime : Tendsto (fun j ↦ -t j) atTop (𝓝 1) := by
    simpa only [t,Function.comp_apply,neg_neg] using (hτL.comp hshiftL).neg
  obtain ⟨W,ψ,hψ,hW,hV,hWM,hStatic⟩ :=
    exists_radon_weakStaticSurfaceShrinker_of_normalized_low_defect_slices
      S (fun j ↦ -t j) (fun j ↦ neg_pos.mpr (ht j)) (ν (-1)) hRegular hNorm hNegTime hDef'
  refine ⟨μ,ν,φ,hμFin,hμ₀,hμ,hφ,⟨hWeak,fun t ht ↦ ⟨(hAll t ht).1,(hAll t ht).2.2⟩⟩,?_⟩
  refine ⟨η ∘ shift ∘ ψ,t ∘ ψ,hη.comp (hshift.comp hψ),
    hτL.comp (hshiftL.comp hψ.tendsto_atTop),fun j ↦ hs (ψ j),?_⟩
  refine ⟨fun j ↦ ht (ψ j),S ∘ ψ,W,fun _ ↦ rfl,fun _ ↦ rfl,hW,hV,hWM,hStatic,?_,?_⟩
  · intro t ht'
    rw [surfaceVarifoldMass_weakShrinkerDilatedVarifold,hWM,(hAll t ht').2.2]
  · intro R hR
    exact (tendsto_normalized_defectLIntegral S (fun j ↦ -t j)
      (fun j ↦ neg_pos.mpr (ht j)) hNegTime hDef' R hR).comp hψ.tendsto_atTop

set_option maxHeartbeats 1600000 in
/-- The normalized low-defect slices of the prescribed-source blowup have
an actual position–plane Radon subsequential limit with the canonical
area weight. This limit has the static weak shrinker equation on the
joint carrier. -/
public theorem exists_radon_weakStaticSurfaceShrinker_of_prescribed_zoom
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
          (∀ t < 0, surfaceVarifoldMass (weakShrinkerDilatedVarifold W t) = ν t) := by
  obtain ⟨μ,ν,φ,hμFin,hμ₀,hμ,hφ,hArea,η,τ,hη,hτ,hPhys,hNeg,S,W,
      hSpos,hSarea,hW,hV,hWeight,hStatic,hDilation,_⟩ :=
    exists_radon_weakStaticSurfaceShrinker_of_prescribed_zoom_with_unit_defect
      hI hT hWin a hCover hChart ha p hp hInv F hFM hTrack hF hFrame hFlow
      ν₀ hν₀ hD hInitial y scales hpos hzero
  exact ⟨μ,ν,φ,hμFin,hμ₀,hμ,hφ,hArea,η,τ,hη,hτ,hPhys,hNeg,S,W,
    hSpos,hSarea,hW,hV,hWeight,hStatic,hDilation⟩

end LeanGeometry.Ilmanen1995
