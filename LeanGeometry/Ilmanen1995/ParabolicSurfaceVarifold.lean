module

public import LeanGeometry.Ilmanen1995.MaterialSurfaceVarifold
public import LeanGeometry.Ilmanen1995.ParabolicMeasure
public import LeanGeometry.Ilmanen1995.WeakAreaBlowup

/-! # Parabolic rescaling on the surface-varifold carrier -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Spatial dilation of a varifold slice. The plane records direction and is
unchanged by the homothety. The weight is its two-dimensional Jacobian. -/
@[expose] public noncomputable def parabolicSurfaceVarifoldRescale (y : E) (scale : ℝ)
    (V : Measure (SurfaceVarifoldPoint E)) : Measure (SurfaceVarifoldPoint E) :=
  ENNReal.ofReal (scale⁻¹ ^ 2) • V.map (fun q ↦ (scale⁻¹ • (q.1 - y), q.2))

omit [FiniteDimensional ℝ E] in
private theorem measurable_parabolicSpaceMap (y : E) (scale : ℝ) :
    Measurable (fun x ↦ scale⁻¹ • (x - y)) :=
  (continuous_const.smul (continuous_id.sub continuous_const)).measurable

private theorem measurable_parabolicPlaneMap (y : E) (scale : ℝ) :
    Measurable (fun q : SurfaceVarifoldPoint E ↦ (scale⁻¹ • (q.1 - y), q.2)) :=
  ((measurable_parabolicSpaceMap y scale).comp measurable_fst).prodMk measurable_snd

/-- Taking spatial mass commutes with parabolic rescaling of the varifold.
In particular the `scale⁻²` factor on mass is unchanged. -/
public theorem surfaceVarifoldMass_parabolicSurfaceVarifoldRescale (y : E) (scale : ℝ)
    (V : Measure (SurfaceVarifoldPoint E)) :
    surfaceVarifoldMass (parabolicSurfaceVarifoldRescale y scale V) =
      parabolicAreaRescale y scale (surfaceVarifoldMass V) := by
  unfold surfaceVarifoldMass parabolicSurfaceVarifoldRescale parabolicAreaRescale
  rw [Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_map measurable_fst (measurable_parabolicPlaneMap y scale),
    Measure.map_map (measurable_parabolicSpaceMap y scale) measurable_fst]
  rfl

/-- A rescaled material pushforward is the pushforward of rescaled material
area and position with the original unoriented tangent variable. -/
public theorem parabolicSurfaceVarifoldRescale_materialSurfaceVarifold
    {M : Type*} [MeasurableSpace M] (μ : Measure M)
    {F : M → E} {G : M → SurfacePlane E} (hF : Measurable F) (hG : Measurable G)
    (y : E) (scale : ℝ) :
    parabolicSurfaceVarifoldRescale y scale (materialSurfaceVarifold μ F G) =
      materialSurfaceVarifold (ENNReal.ofReal (scale⁻¹ ^ 2) • μ)
        (fun x ↦ scale⁻¹ • (F x - y)) G := by
  have hMap : Measurable (fun x ↦ (scale⁻¹ • (F x - y), G x)) :=
    ((measurable_parabolicSpaceMap y scale).comp hF).prodMk hG
  unfold parabolicSurfaceVarifoldRescale materialSurfaceVarifold
  rw [Measure.map_map (measurable_parabolicPlaneMap y scale) (hF.prodMk hG),
    Measure.map_smul _ hMap.aemeasurable]
  rfl

/-- For a genuine material immersion, the tangent variable of the
rescaled immersion is the same initial chart differential direction.
Thus the varifold rescaling is the actual immersion pushforward of the
rescaled material area. -/
public theorem parabolicSurfaceVarifoldRescale_immersedMaterialSurfaceVarifold
    {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    (a : ι → OpenPartialHomeomorph M (ℝ × ℝ)) (p : ι → ℝ × ℝ → M)
    (hCover : ∀ x, ∃ i, x ∈ (a i).source) (F : M → E)
    (hImm : ∀ i z, z ∈ (a i).target →
      LinearIndependent ℝ (fun j : Fin 2 ↦ fderiv ℝ (F ∘ p i) z (![(1,0),(0,1)] j)))
    (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target)
    (ha : ∀ i j, ContDiffOn ℝ 1 ((a i).symm.trans (a j)) ((a i).symm.trans (a j)).source)
    (hF : ∀ i, ContDiffOn ℝ 2 (F ∘ p i) (a i).target)
    (hFm : Measurable F) (μ : Measure M) (y : E) {scale : ℝ} (hScale : scale ≠ 0) :
    parabolicSurfaceVarifoldRescale y scale (immersedMaterialSurfaceVarifold a p hCover F hImm μ) =
      immersedMaterialSurfaceVarifold a p hCover (fun x ↦ scale⁻¹ • (F x - y))
        (fun i z hz ↦ chartSurfaceImmersion_ambient_smul_sub (F ∘ p i) z scale⁻¹
          (inv_ne_zero hScale) y (hImm i z hz)) (ENNReal.ofReal (scale⁻¹ ^ 2) • μ) := by
  have hG := (continuous_materialSurfacePlane a p hCover F hImm hInv ha hF).measurable
  unfold immersedMaterialSurfaceVarifold
  rw [parabolicSurfaceVarifoldRescale_materialSurfaceVarifold μ hFm hG,
    materialSurfacePlane_ambient_smul_sub a p hCover F hImm scale⁻¹ (inv_ne_zero hScale) y]

/-- Vague convergence of the plane-sensitive varifolds implies vague
convergence of spatial mass. Pulling back a spatial test along the first
projection preserves compact support because the Grassmannian is compact. -/
public theorem VagueMeasureTendsto.surfaceVarifoldMass {ι : Type*}
    {V : ι → Measure (SurfaceVarifoldPoint E)} {l : Filter ι}
    {W : Measure (SurfaceVarifoldPoint E)} (h : VagueMeasureTendsto V l W) :
    VagueMeasureTendsto (fun i ↦ surfaceVarifoldMass (V i)) l (surfaceVarifoldMass W) := by
  intro f hf hfc
  let g : SurfaceVarifoldPoint E → ℝ := f ∘ Prod.fst
  have hg : Continuous g := hf.comp continuous_fst
  have hgc : HasCompactSupport g := by
    change IsCompact (closure (Function.support g))
    refine (isProperMap_fst_of_compactSpace.isCompact_preimage hfc).of_isClosed_subset
      isClosed_closure (closure_minimal ?_ (isClosed_closure.preimage continuous_fst))
    intro q hq
    exact subset_closure (show q.1 ∈ Function.support f from hq)
  have hIntegral (ν : Measure (SurfaceVarifoldPoint E)) :
      (∫ x, f x ∂(_root_.LeanGeometry.Ilmanen1995.surfaceVarifoldMass ν)) = ∫ q, g q ∂ν :=
    integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable
  simp only [hIntegral]
  exact h g hg hgc

end LeanGeometry.Ilmanen1995
