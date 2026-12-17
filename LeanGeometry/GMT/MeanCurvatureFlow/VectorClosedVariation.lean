module
public import LeanGeometry.Huisken1990.SliceAtlas
public import LeanGeometry.Geometry.Submanifold.Variation.MaterialVariation

namespace LeanGeometry.GMT.MeanCurvatureFlow
open Set Filter Function Topology MeasureTheory
open scoped Manifold ContDiff InnerProductSpace
open LeanGeometry.Huisken1990 LeanGeometry.Ilmanen1995
noncomputable section
variable {m n : ℕ} {P E : Type*} [TopologicalSpace P] [CompactSpace P]
  [MeasurableSpace P] [BorelSpace P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local notation "X" => (Fin n → ℝ)
local notation "e" => (fun i : Fin n ↦ (Pi.single i (1 : ℝ) : X))

/-- Sum the local vector first-variation formula over material charts. -/
public theorem sum_material_firstVariation (C : MaterialCoordinates m n P)
    (ho : ∀ i, IsOpenEmbedding (C.chart i)) (F Y : P → E) (w : Fin m → P → ℝ)
    (hF : ∀ i, ContDiff ℝ 2 (F ∘ C.chart i))
    (hY : ∀ i, ContDiff ℝ 1 (Y ∘ C.chart i)) (hYc : Continuous Y)
    (hinj : ∀ i x, Injective (fderiv ℝ (F ∘ C.chart i) x))
    (hreg : ∀ i x, LinearIndependent ℝ (fun j ↦ fderiv ℝ (F ∘ C.chart i) x (e j)))
    (hw : ∀ i j, ContDiff ℝ 1 (w i ∘ C.chart j))
    (hwsub : ∀ i, tsupport (w i) ⊆ range (C.chart i))
    (hwcomp : ∀ i, HasCompactSupport (w i ∘ C.chart i))
    (hwsum : ∀ p, ∑ i, w i p = 1) :
    (∑ i, ∫ x, (w i ∘ C.chart i) x * (C.density F i x *
      (chartTangentDivergence (F ∘ C.chart i) e (Y ∘ C.chart i) x +
        ⟪chartMeanCurvatureVector (F ∘ C.chart i) e x, (Y ∘ C.chart i) x⟫_ℝ))) = 0 := by
  let g (i : Fin m) : P → E := C.gradient F (w i)
  have hg (i j : Fin m) (x : X) : g i (C.chart j x) =
      chartGradient (F ∘ C.chart j) e (w i ∘ C.chart j) x :=
    C.gradient_chart F (w i) (fun k ↦ (hF k).differentiable (by norm_num))
      (fun k ↦ (hw i k).differentiable_one) hinj j x
  have hgc (i) : Continuous (g i) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨j,x,rfl⟩ := C.cover p
    apply (ho j).continuousAt_iff.mp
    rw [show g i ∘ C.chart j = _ from funext (hg i j)]
    exact (MaterialCoordinates.continuous_chartGradient (hF j) (hw i j) (hreg j)).continuousAt
  have hgs (i) (p) (hp : p ∉ range (C.chart i)) : g i p = 0 := by
    obtain ⟨j,x,rfl⟩ := C.cover p
    have hx : x ∉ tsupport (w i ∘ C.chart j) := fun h ↦ hp
      (hwsub i (tsupport_comp_subset_preimage (w i) (ho j).continuous h))
    rw [hg]
    simp [chartGradient, fderiv_of_notMem_tsupport ℝ hx]
  have hsum (p : P) : ∑ i, g i p = 0 := by
    obtain ⟨j,x,rfl⟩ := C.cover p
    simp_rw [hg, chartGradient]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    rw [← Finset.sum_smul]
    have hd := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      ((hw i j).differentiable_one x).hasFDerivAt)
    have heq : (fun z ↦ ∑ i, (w i ∘ C.chart j) z) = fun _ ↦ (1 : ℝ) :=
      funext fun z ↦ hwsum (C.chart j z)
    rw [heq] at hd
    have hz := DFunLike.congr_fun (hd.unique (hasFDerivAt_const 1 x)) (e k)
    simp only [sum_apply, zero_apply] at hz
    rw [hz, zero_smul]
  let μ := C.inducedMeasure F
  let : IsFiniteMeasure μ := C.finite_inducedMeasure ho F (fun i ↦ (hF i).of_le (by norm_num))
  have piece (i : Fin m) :
      (∫ x, (w i ∘ C.chart i) x * (C.density F i x *
        (chartTangentDivergence (F ∘ C.chart i) e (Y ∘ C.chart i) x +
          ⟪chartMeanCurvatureVector (F ∘ C.chart i) e x, (Y ∘ C.chart i) x⟫_ℝ))) =
        -(∫ p, ⟪g i p, Y p⟫_ℝ ∂μ) := by
    rw [C.integral_inducedMeasure F (fun j ↦ (hF j).of_le (by norm_num)) i
      (fun p ↦ ⟪g i p, Y p⟫_ℝ) (fun p hp ↦ by
        by_contra h
        exact hp (by simp [hgs i p h]))]
    have h := firstVariation_material_with_cutoff volume e (U := univ) isOpen_univ
      (F := F ∘ C.chart i) (Y := Y ∘ C.chart i) (hF i).contDiffOn (hY i).contDiffOn
      (fun x _ ↦ hreg i x) (hw i i) (hwcomp i) (subset_univ _)
    simpa only [MaterialCoordinates.density, hg, Function.comp_apply] using h
  have hint (i : Fin m) : Integrable (fun p ↦ ⟪g i p, Y p⟫_ℝ) μ :=
    ((hgc i).inner hYc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [piece]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ ↦ hint i)]
  simp [← sum_inner, hsum]

omit [BorelSpace P] in
/-- A smooth finite material cover admits compatible compactly supported
cutoffs whose sum is one. -/
public theorem exists_material_partition
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ P] [T2Space P]
    (C : MaterialCoordinates m n P)
    (ho : ∀ i, IsOpenEmbedding (C.chart i))
    (hc : ∀ i, ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (C.chart i)) :
    ∃ w : Fin m → P → ℝ,
      (∀ i, Continuous (w i)) ∧
      (∀ i p, 0 ≤ w i p) ∧
      (∀ i j, ContDiff ℝ 1 (w i ∘ C.chart j)) ∧
      (∀ i, tsupport (w i) ⊆ range (C.chart i)) ∧
      (∀ i, HasCompactSupport (w i ∘ C.chart i)) ∧
      (∀ p, ∑ i, w i p = 1) := by
  classical
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
  have hex := SmoothPartitionOfUnity.exists_isSubordinate I (ι := Fin m) (s := (univ : Set P))
    isClosed_univ (fun i ↦ range (C.chart i)) (fun i ↦ (ho i).isOpen_range)
    (fun p _ ↦ mem_iUnion.mpr (C.cover p))
  let ρ := hex.choose
  have hsub : ρ.IsSubordinate (fun i ↦ range (C.chart i)) := hex.choose_spec
  let w (i : Fin m) : P → ℝ := ρ i
  refine ⟨w, fun i ↦ (ρ i).contMDiff.continuous, fun i p ↦ ρ.nonneg i p, ?_, hsub, ?_, ?_⟩
  · intro i j
    exact (contMDiff_iff_contDiff.mp ((ρ i).contMDiff.comp (hc j))).of_le (by simp)
  · intro i
    apply HasCompactSupport.of_support_subset_isCompact ((ho i).isEmbedding.isInducing.isCompact_preimage'
      (isClosed_tsupport (w i)).isCompact (hsub i))
    exact fun _ hx ↦ subset_tsupport (w i) hx
  · intro p
    simpa only [finsum_eq_sum_of_fintype, w] using ρ.sum_eq_one (mem_univ p)

end
end LeanGeometry.GMT.MeanCurvatureFlow
