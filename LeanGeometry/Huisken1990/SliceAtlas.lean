module

public import LeanGeometry.Huisken1990.MaterialGradient
public import LeanGeometry.Huisken1990.ManifoldCoordinates

/-! # Integration atlas of one immersed slice

Subordinate smooth cutoffs and their tangent gradients are constructed on the
material manifold, so the atlas also applies at self-intersections.
-/

namespace LeanGeometry.Huisken1990.MaterialCoordinates

open Function Set Topology MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

noncomputable section
variable {m n : ℕ} {P E : Type*} [TopologicalSpace P] [MeasurableSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "X" => Fin n → ℝ
local notation "e" => fun i : Fin n ↦ (Pi.single i (1 : ℝ) : Fin n → ℝ)
local notation "I" => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
local notation "IX" => 𝓘(ℝ, Fin n → ℝ)

/-- The ambient tangent gradient is continuous in a regular coordinate chart. -/
public theorem continuous_chartGradient {F : X → E} {w : X → ℝ}
    (hF : ContDiff ℝ 2 F) (hw : ContDiff ℝ 1 w)
    (hreg : ∀ x, LinearIndependent ℝ fun j ↦ fderiv ℝ F x (e j)) :
    Continuous (chartGradient F e w) := by
  apply continuous_finsetSum
  intro j _
  apply ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const).smul
  apply continuous_iff_continuousAt.mpr
  intro x
  have hv (j : Fin n) : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ F y (e j)) x :=
    (hF.contDiffAt.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  exact (contDiffAt_dualTangent hv (hreg x) j).continuousAt

variable [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ P] [CompactSpace P] [T2Space P]

/-- The induced integration atlas on a smooth compact immersed slice. Its
cutoffs come from a subordinate partition of unity and its change of area
from the glued Gram measure of the reference immersion. -/
@[expose] public def surfaceIntegrationAtlas (C : MaterialCoordinates m n P)
    (ho : ∀ i, IsOpenEmbedding (C.chart i)) (hc : ∀ i, ContMDiff IX I ∞ (C.chart i))
    (F N : P → E) (H : P → ℝ) (R : P → E) (b : P → OrthonormalBasis (Fin (n+1)) ℝ E)
    (hb : ∀ p, b p 0 = N p) (hF : ∀ i, ContDiff ℝ 2 (F ∘ C.chart i))
    (hN : ∀ i, ContDiff ℝ 1 (N ∘ C.chart i)) (hR : ∀ i, ContDiff ℝ 1 (R ∘ C.chart i))
    (hpos : ∀ i x, 0 < C.density R i x)
    (hgeom : ∀ i x,
      let v := fun j ↦ fderiv ℝ (F ∘ C.chart i) x (e j)
      Injective (fderiv ℝ (F ∘ C.chart i) x) ∧ LinearIndependent ℝ v ∧
        (∀ j, ⟪v j, N (C.chart i x)⟫_ℝ = 0) ∧
        Submodule.span ℝ (insert (N (C.chart i x)) (range v)) = ⊤ ∧
        H (C.chart i x) = spatialChartMeanCurvature (F ∘ C.chart i) (N ∘ C.chart i) e x) :
    SurfaceIntegrationAtlas (Fin m) n P E (C.inducedMeasure R) F H (C.areaRatio F R) b := by
  classical
  have hex := SmoothPartitionOfUnity.exists_isSubordinate I (ι := Fin m) (s := (univ : Set P))
    isClosed_univ (fun i ↦ range (C.chart i)) (fun i ↦ (ho i).isOpen_range)
    (fun p _ ↦ mem_iUnion.mpr (C.cover p))
  let ρ := hex.choose
  have hsub : ρ.IsSubordinate (fun i ↦ range (C.chart i)) := hex.choose_spec
  let w (i : Fin m) : P → ℝ := ρ i
  have hw (i j : Fin m) : ContDiff ℝ 1 (w i ∘ C.chart j) :=
    (contMDiff_iff_contDiff.mp ((ρ i).contMDiff.comp (hc j))).of_le (by simp)
  have hg (i j : Fin m) (x : X) :
      C.gradient F (w i) (C.chart j x) = chartGradient (F ∘ C.chart j) e (w i ∘ C.chart j) x :=
    C.gradient_chart F (w i) (fun k ↦ (hF k).differentiable (by norm_num))
      (fun k ↦ (hw i k).differentiable_one) (fun k y ↦ (hgeom k y).1) j x
  refine {
    chart := C.chart
    cover := C.cover
    weight := w
    gradient := fun i ↦ C.gradient F (w i)
    weight_cont := fun i ↦ (ρ i).contMDiff.continuous
    gradient_cont := ?_
    partition := fun p ↦ ?_
    weight_support := fun i ↦ (subset_tsupport _).trans (hsub i)
    gradient_support := ?_
    cutoff_compact := ?_
    cutoff_smooth := hw
    immersion_smooth := hF
    normal_smooth := ?_
    adapted := ?_
    curvature_chart := ?_
    gradient_chart := hg
    changeArea := fun i f _ hf ↦ C.changeArea F R (fun j ↦ (hF j).of_le (by norm_num)) hR hpos i f hf }
  · intro i
    apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨j,x,rfl⟩ := C.cover p
    apply (ho j).continuousAt_iff.mp
    rw [show C.gradient F (w i) ∘ C.chart j = _ from funext (hg i j)]
    exact (continuous_chartGradient (hF j) (hw i j) (fun y ↦ (hgeom j y).2.1)).continuousAt
  · simpa only [finsum_eq_sum_of_fintype, w] using ρ.sum_eq_one (mem_univ p)
  · intro i p hp
    obtain ⟨j,x,rfl⟩ := C.cover p
    have hx : x ∉ tsupport (w i ∘ C.chart j) := fun h ↦ hp
      (hsub i (tsupport_comp_subset_preimage (w i) (ho j).continuous h))
    rw [hg]
    simp [chartGradient, fderiv_of_notMem_tsupport ℝ hx]
  · intro i
    apply HasCompactSupport.of_support_subset_isCompact ((ho i).isEmbedding.isInducing.isCompact_preimage'
      (isClosed_tsupport (w i)).isCompact (hsub i))
    exact fun _ hx ↦ subset_tsupport (w i) hx
  · intro i
    simpa only [hb, comp_def] using (hN i).differentiable_one
  · intro i x
    simpa only [hb] using
      And.intro (hgeom i x).2.1 (And.intro (hgeom i x).2.2.1 (hgeom i x).2.2.2.1)
  · intro i x
    simpa only [hb, comp_def] using (hgeom i x).2.2.2.2

end
end LeanGeometry.Huisken1990.MaterialCoordinates
