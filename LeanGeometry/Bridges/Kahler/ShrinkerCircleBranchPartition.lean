module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchCover
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchOrder
import LeanGeometry.Bridges.Kahler.TangentChangeOfVariables
import LeanGeometry.Bridges.Kahler.TangentFormPullback

/-! # Independence of the ordinary branch partition and tangent coordinates -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Set KAWA MulAction Filter MeasureTheory
open scoped Manifold ContDiff Topology Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)

local notation "V" => (Fin m → ℂ)

open Function

/-- A partition of the ordinary branch of the given order. The coordinates
on the hyperplane may be chosen separately in every power chart. -/
structure BranchPartition (D : Submodule ℂ E) where
  chart : ℕ → C.BranchPowerChart D
  coord : ℕ → (D ≃L[ℂ] V)
  piece : ℕ → Set V
  measurable : ∀ i, MeasurableSet (piece i)
  mem : ∀ i, ∀ p ∈ piece i, ((coord i).symm p : E) ∈ (chart i).U
  disjoint : Pairwise (Disjoint on fun i ↦
    (fun p ↦ (chart i).chart.symm ((coord i).symm p : E)) '' piece i)
  cover : (⋃ i, (fun p ↦ (chart i).chart.symm ((coord i).symm p : E)) '' piece i) =
    {q | q ∈ C.branch D ∧ Nat.card (orbitStabilizer q) = Nat.card (linearFixingSubgroup C.ρ D)}

variable {C}
variable {D : Submodule ℂ (Fin (m + 1) → ℂ)} (S : C.BranchPartition D)
    (B : D ≃L[ℂ] (Fin m → ℂ))
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : orbitRel.Quotient Circle (hw.circleLevel u hgen t) → Y)
    (R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ)

/-- The tangential density in the coordinates chosen for a single piece. -/
@[expose] noncomputable def BranchPartition.density (i : ℕ) (p : V) : ℂ :=
  let G := fun y : V ↦ F ((S.chart i).chart.symm ((S.coord i).symm y : E))
  R (G p) (fun j ↦ fderiv ℝ G p (complexFrame m j))

private theorem BranchPartition.image_eq (i : ℕ) :
    (fun p ↦ (S.chart i).chart.symm (B.symm p : E)) ''
        (((S.coord i).symm.trans B) '' S.piece i) =
      (fun p ↦ (S.chart i).chart.symm ((S.coord i).symm p : E)) '' S.piece i := by
  rw [Set.image_image]
  simp only [ContinuousLinearEquiv.trans_apply, B.symm_apply_apply]

private theorem BranchPartition.mem_image (i : ℕ)
    {p : V} (hp : p ∈ ((S.coord i).symm.trans B) '' S.piece i) :
    (B.symm p : E) ∈ (S.chart i).U := by
  obtain ⟨p, hp, rfl⟩ := hp
  simpa only [ContinuousLinearEquiv.trans_apply, B.symm_apply_apply] using S.mem i p hp

private theorem BranchPartition.measurable_image (i : ℕ) :
    MeasurableSet (((S.coord i).symm.trans B) '' S.piece i) :=
  ((S.coord i).symm.trans B).toHomeomorph.measurableEmbedding.measurableSet_image'
    (S.measurable i)

private theorem BranchPartition.differentiableAt
    (hF : ∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (F ∘ C.proj) z)
    (i : ℕ) {p : V} (hp : p ∈ S.piece i) :
    DifferentiableAt ℝ (fun y : V ↦ F ((S.chart i).chart.symm (B.symm y : E)))
      (((S.coord i).symm.trans B) p) := by
  let L : V →L[ℝ] E := (D.subtypeL.comp B.symm.toContinuousLinearMap).restrictScalars ℝ
  let z := ((S.coord i).symm.trans B) p
  have hz : L z ∈ (S.chart i).U := S.mem_image B i (mem_image_of_mem _ hp)
  have hu := (S.chart i).subset hz
  have hd := hF (L z) ⟨hu, C.image_proj ▸ mem_image_of_mem _ hu⟩
  refine (hd.comp z L.differentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [(L.continuous.continuousAt (x := z)) ((S.chart i).isOpen_U.mem_nhds hz)] with y hy
  exact congrArg F ((S.chart i).chart_symm_apply_of_mem (B.symm y) hy)

private theorem BranchPartition.exists_pieces
    (hD : letI := C.finite
      D ∈ (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes) :
    ∃ T : C.BranchPieces D B, T.chart = S.chart ∧
      T.piece = fun i ↦ ((S.coord i).symm.trans B) '' S.piece i := by
  refine C.exists_branchPieces_of_partition D B hD S.chart _
    (S.measurable_image B) (fun i _ hp ↦ S.mem_image B i hp) ?_ ?_
  · simp only [S.image_eq B]
    exact S.disjoint
  · simp only [S.image_eq B]
    exact S.cover.trans (C.branch_inter_iUnion_chart_source D hD).symm

private theorem BranchPartition.integral_change
    (T : C.BranchPieces D B) (ht : T.chart = S.chart)
    (ht' : T.piece = fun i ↦ ((S.coord i).symm.trans B) '' S.piece i)
    (hF : ∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (F ∘ C.proj) z) (i : ℕ) :
    (IntegrableOn (T.density F R i) (T.piece i) ↔ IntegrableOn (S.density F R i) (S.piece i)) ∧
      (∫ y in T.piece i, T.density F R i y) = ∫ x in S.piece i, S.density F R i x := by
  rw [ht']
  refine integrableOn_image_iff_and_setIntegral_eq ((S.coord i).symm.trans B)
    (S.measurable i) ?_
  intro p hp
  unfold BranchPieces.density BranchPartition.density
  rw [ht]
  refine formPullback_eq_abs_det_smul R ((S.coord i).symm.trans B)
    (G := fun y : V ↦ F ((S.chart i).chart.symm ((S.coord i).symm y : E)))
    (S.differentiableAt B F hF i hp) ?_
  refine Eventually.of_forall fun y ↦ ?_
  simp only [comp_apply, ContinuousLinearEquiv.trans_apply, B.symm_apply_apply]

variable (C)

/-- Every reflecting hyperplane admits an ordinary branch partition. -/
theorem nonempty_branchPartition (D : Submodule ℂ E)
    (hD : letI := C.finite
      D ∈ (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes) :
    Nonempty (C.BranchPartition D) := by
  let := C.finite
  let B := (ramificationCoordinates C.ρ C.injective ⟨D, hD⟩).tangentEquiv
  obtain ⟨T⟩ := C.nonempty_branchPieces D B hD
  obtain ⟨hd, hc⟩ := T.partition hD
  exact ⟨⟨T.chart, fun _ ↦ B, T.piece, T.measurable, T.mem, hd,
    hc.trans (C.branch_inter_iUnion_chart_source D hD)⟩⟩

variable {C}

/-- The contribution of one branch computed on any partition of its
ordinary locus of generic order. All series are absolutely convergent. -/
theorem BranchPartition.integral_eq_tsum
    (hD : letI := C.finite
      D ∈ (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes)
    (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (hF : ∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (F ∘ C.proj) z)
    (hθ : ∀ z ∈ C.liftedOverlap C, θ z =
      (R (F (C.proj z))).compContinuousLinearMap (fderiv ℝ (F ∘ C.proj) z)) :
    letI := C.finite
    let b := (ramificationCoordinates C.ρ C.injective ⟨D, hD⟩).tangentEquiv
    let r := Nat.card (linearFixingSubgroup C.ρ D)
    (∀ i, IntegrableOn (S.density F R i) (S.piece i)) ∧
      Summable (fun i ↦ ‖∫ p in S.piece i, S.density F R i p‖) ∧
      (Nat.card H : ℝ)⁻¹ • (((r : ℝ) - 1) •
        ∫ p : V, θ (b.symm p : E) (fun j ↦ (b.symm (complexFrame m j) : E))) =
        (1 - 1 / (r : ℝ)) • ∑' i, ∫ p in S.piece i, S.density F R i p := by
  let := C.finite
  intro b r
  obtain ⟨T, ht, ht'⟩ := S.exists_pieces b hD
  have he := S.integral_change b F R T ht ht' hF
  have hf := (integral_log_normSq_ramificationProduct_smul_testDDC C.ρ
    (ramificationCoordinates C.ρ C.injective) θ).2.1 ⟨D, hD⟩
  obtain ⟨hi, hs, hv⟩ := T.integral_eq_tsum F R hD θ hF hθ hf
  refine ⟨fun i ↦ (he i).1.mp (hi i), ?_⟩
  simp_rw [fun i ↦ (he i).2] at hs hv
  exact ⟨hs, hv⟩

/-- The unweighted ordinary branch integral does not depend on the choice
of the countable partition, the power charts or the tangent coordinates. -/
theorem BranchPartition.tsum_eq (T : C.BranchPartition D)
    (hD : letI := C.finite
      D ∈ (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes)
    (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (hF : ∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (F ∘ C.proj) z)
    (hθ : ∀ z ∈ C.liftedOverlap C, θ z =
      (R (F (C.proj z))).compContinuousLinearMap (fderiv ℝ (F ∘ C.proj) z)) :
    (∑' i, ∫ p in S.piece i, S.density F R i p) =
      ∑' i, ∫ p in T.piece i, T.density F R i p := by
  let := C.finite
  have hr : 1 < (Nat.card (linearFixingSubgroup C.ρ D) : ℝ) := by
    exact_mod_cast one_lt_card_linearFixingSubgroup C.ρ D hD
  have hn : 1 - 1 / (Nat.card (linearFixingSubgroup C.ρ D) : ℝ) ≠ 0 :=
    (sub_pos.mpr ((div_lt_one (lt_trans zero_lt_one hr)).mpr hr)).ne'
  apply smul_right_injective ℂ hn
  exact (S.integral_eq_tsum F R hD θ hF hθ).2.2.symm.trans
    (T.integral_eq_tsum F R hD θ hF hθ).2.2

variable (C)

/-- Sum the ordinary branch integrals with their generic coefficients.
The pieces need only partition the specified stratum downstairs. -/
theorem ramificationPairing_eq_sum_branchPartition
    (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (hF : ∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (F ∘ C.proj) z)
    (hθ : ∀ z ∈ C.liftedOverlap C, θ z =
      (R (F (C.proj z))).compContinuousLinearMap (fderiv ℝ (F ∘ C.proj) z)) :
    letI := C.finite
    ∀ T : ∀ d : (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes,
      C.BranchPartition d.val,
      C.ramificationPairing θ =
        ∑ d, (1 - 1 / (Nat.card (linearFixingSubgroup C.ρ d.val) : ℝ)) •
          ∑' i, ∫ p in (T d).piece i, (T d).density F R i p := by
  let := C.finite
  intro T
  rw [ramificationPairing, Finset.smul_sum]
  exact Finset.sum_congr rfl fun d _ ↦ ((T d).integral_eq_tsum F R d.property θ hF hθ).2.2

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
