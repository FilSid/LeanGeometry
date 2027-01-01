module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchCoordinate
import LeanGeometry.Bridges.Kahler.ShrinkerCirclePowerParameters
import LeanGeometry.Bridges.Kahler.ShrinkerCirclePowerPullback
import LeanGeometry.Bridges.Kahler.TangentChangeOfVariablesPiece
import LeanGeometry.Topology.CoordinatePartitionPreimage
import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchCover
import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchOrder
import LeanGeometry.Analysis.IntegralPieces
import LeanGeometry.Bridges.Kahler.ShrinkerCircleTestPullback

/-! # Countable coordinate partitions of an ordinary branch -/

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

local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

/-- Countably many coordinates on one ordinary branch. The pieces have
disjoint images on the branch and cover all points of generic order.
They may also include points of larger order. -/
structure BranchCoordinatePartition (D : Submodule ℂ E) (B : D ≃L[ℂ] V) where
  U : ℕ → Set Q
  W : ℕ → Set V
  L : ℕ → Q → V
  inv : ℕ → V → Q
  piece : ℕ → Set V
  isOpen : ∀ i, IsOpen (U i)
  bij : ∀ i, BijOn (L i) (C.branch D ∩ U i) (W i)
  left : ∀ i, LeftInvOn (inv i) (L i) (C.branch D ∩ U i)
  hol : ∀ i (p : V), (B.symm p : E) ∈ C.U → C.proj (B.symm p : E) ∈ U i →
    DifferentiableAt ℂ (fun y ↦ L i (C.proj (B.symm y : E))) p
  measurable : ∀ i, MeasurableSet (piece i)
  subset : ∀ i, piece i ⊆ W i
  disjoint : Pairwise (Disjoint on fun i ↦ inv i '' piece i)
  cover : {q | q ∈ C.branch D ∧ Nat.card (orbitStabilizer q) =
    Nat.card (linearFixingSubgroup C.ρ D)} ⊆ ⋃ i, inv i '' piece i

variable {C}
variable {D : Submodule ℂ (Fin (m + 1) → ℂ)} {B : D ≃L[ℂ] (Fin m → ℂ)}
    (T : C.BranchCoordinatePartition D B)
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : orbitRel.Quotient Circle (hw.circleLevel u hgen t) → Y)
    (R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ)

/-- The power charts provide such a partition, chosen independently
of the representative and test. -/
theorem exists_branchCoordinatePartition (C : hw.CircleQuotientChart u hgen t x)
    (D : Submodule ℂ E) (B : D ≃L[ℂ] V)
    (hD : letI := C.finite
      D ∈ (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes) :
    ∃ T : C.BranchCoordinatePartition D B, ∀ F : Q → Y,
      (∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (F ∘ C.proj) z) →
        ∀ i, ∀ p ∈ T.W i, DifferentiableAt ℝ (F ∘ T.inv i) p := by
  obtain ⟨S⟩ := C.nonempty_branchPieces D B hD
  obtain ⟨hd, he⟩ := S.partition hD
  rw [C.branch_inter_iUnion_chart_source D hD] at he
  refine ⟨⟨fun i ↦ (S.chart i).chart.source, fun i ↦ {p | (B.symm p : E) ∈ (S.chart i).U},
    fun i q ↦ B (((S.chart i).B.e ((S.chart i).chart q)).2),
    fun i p ↦ (S.chart i).chart.symm (B.symm p : E), S.piece,
    fun i ↦ (S.chart i).chart.open_source,
    fun i ↦ ((S.chart i).bijOn_tangent_coordinate B hD).1,
    fun i ↦ ((S.chart i).bijOn_tangent_coordinate B hD).2,
    fun i ↦ (S.chart i).differentiableAt_tangent_coordinate B,
    S.measurable, fun i _ h ↦ S.mem i _ h, hd, he.ge⟩, ?_⟩
  intro G hG i p hp
  exact (S.chart i).differentiableAt_tangent_inverse B G hG p hp

/-- Piecewise integration over an ordinary branch in arbitrary compatible
coordinates. The pieces can include points of higher stabilizer order. -/
theorem BranchCoordinatePartition.integral_eq_tsum
    (hD : letI := C.finite
      D ∈ (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes)
    (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (hF : ∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (F ∘ C.proj) z)
    (hθ : ∀ z ∈ C.liftedOverlap C, θ z =
      (R (F (C.proj z))).compContinuousLinearMap (fderiv ℝ (F ∘ C.proj) z))
    (hd : ∀ i, ∀ p ∈ T.W i, DifferentiableAt ℝ (F ∘ T.inv i) p)
    (hf : Integrable fun p : V ↦ θ (B.symm p : E)
      (fun j ↦ (B.symm (complexFrame m j) : E))) :
    let r := Nat.card (linearFixingSubgroup C.ρ D)
    let g := fun i ↦ branchCoordinateDensity (T.inv i) F R
    (∀ i, IntegrableOn (g i) (T.piece i)) ∧
      Summable (fun i ↦ ‖∫ p in T.piece i, g i p‖) ∧
      (Nat.card H : ℝ)⁻¹ • (((r : ℝ) - 1) •
        ∫ p : V, θ (B.symm p : E) (fun j ↦ (B.symm (complexFrame m j) : E))) =
        (1 - 1 / (r : ℝ)) • ∑' i, ∫ p in T.piece i, g i p := by
  intro r g
  let π := fun p : V ↦ C.proj (B.symm p : E)
  obtain ⟨S⟩ := C.nonempty_branchPieces D B hD
  let Z := ⋃ i, S.piece i
  let f := fun p : V ↦ θ (B.symm p : E) (fun j ↦ (B.symm (complexFrame m j) : E))
  have hs : Z ⊆ {p | (B.symm p : E) ∈ C.U} :=
    iUnion_subset fun i p hp ↦ (S.chart i).subset (S.mem i p hp)
  let A := fun i ↦ T.L i ∘ π
  let M := fun i ↦ (Z ∩ π ⁻¹' T.U i) ∩ A i ⁻¹' T.piece i
  have hchange (i : ℕ) : MeasurableSet (M i) ∧ IntegrableOn (g i) (T.piece i) ∧
      (∫ p in T.piece i, g i p) = ∫ p in M i, f p := by
    obtain ⟨hm, hinj, hae⟩ := S.ae_image_branch_coordinate (T.L i) hD (T.isOpen i) (T.bij i)
      (fun p hp hu ↦ (T.hol i p hp hu).restrictScalars ℝ)
    refine integrableOn_and_setIntegral_eq_of_subset_ae_image
      (A' := fun p ↦ (fderiv ℂ (A i) p).restrictScalars ℝ) (g := g i) (f := f) hm
      (fun p hp ↦ (T.hol i p (hs hp.1) hp.2).hasFDerivAt.restrictScalars ℝ)
      hinj hae ?_ hf.integrableOn (T.measurable i) (T.subset i)
    intro p hp
    exact C.tangent_density_in_coordinate D B (T.L i) (T.inv i) F R (T.isOpen i) (T.bij i)
      (T.left i) θ hF hθ (hd i) p (hs hp.1) hp.2 (T.hol i p (hs hp.1) hp.2)
  have hc : π '' Z ⊆ ⋃ i, T.inv i '' T.piece i := by
    have he := (S.bijOn hD).image_eq
    rw [C.branch_inter_iUnion_chart_source D hD] at he
    exact he.subset.trans T.cover
  have hπ : MapsTo π Z (C.branch D) := fun p hp ↦
    ⟨_, ⟨hs hp, (B.symm p).property⟩, rfl⟩
  obtain ⟨hdis, hcov⟩ := disjoint_partition_of_inv_image hπ T.bij T.left T.subset T.disjoint hc
  have ht := hasSum_setIntegral_of_eqOn (fun _ : ℕ ↦ f) (T := M)
    (fun i ↦ (hchange i).1) hdis hf (fun _ _ _ ↦ rfl)
  refine ⟨fun i ↦ (hchange i).2.1, ?_⟩
  simp_rw [fun i ↦ (hchange i).2.2]
  refine ⟨ht.2.1, ?_⟩
  rw [ht.2.2.tsum_eq, show (⋃ i, M i) = Z from hcov]
  refine C.integral_eq_setIntegral_of_injOn_branch_proj D B hD (MeasurableSet.iUnion S.measurable)
    hs S.inj S.ae θ ?_ hf
  intro j z hz
  exact C.testForm_pullback_action C F R hF hθ j z ⟨hz, C.image_proj ▸ mem_image_of_mem _ hz⟩

variable (C)

/-- The normalized pairing is a sum of ordinary branch integrals.
Coordinates can vary along each branch and across the branches. -/
theorem ramificationPairing_eq_sum_branchCoordinatePartition
    (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (hF : ∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (F ∘ C.proj) z)
    (hθ : ∀ z ∈ C.liftedOverlap C, θ z =
      (R (F (C.proj z))).compContinuousLinearMap (fderiv ℝ (F ∘ C.proj) z)) :
    letI := C.finite
    let I := ↥(ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes
    let b := fun d : I ↦ (ramificationCoordinates C.ρ C.injective d).tangentEquiv
    ∀ T : ∀ d : I, C.BranchCoordinatePartition d.val (b d),
      (∀ d i, ∀ p ∈ (T d).W i, DifferentiableAt ℝ (F ∘ (T d).inv i) p) →
      let g := fun d i ↦ branchCoordinateDensity ((T d).inv i) F R
      (∀ d i, IntegrableOn (g d i) ((T d).piece i)) ∧
      (∀ d, Summable (fun i ↦ ‖∫ p in (T d).piece i, g d i p‖)) ∧
        C.ramificationPairing θ =
          ∑ d, (1 - 1 / (Nat.card (linearFixingSubgroup C.ρ d.val) : ℝ)) •
            ∑' i, ∫ p in (T d).piece i, g d i p := by
  let := C.finite
  intro I b T hd g
  have hf := (integral_log_normSq_ramificationProduct_smul_testDDC C.ρ
    (ramificationCoordinates C.ρ C.injective) θ).2.1
  have h (d : I) := (T d).integral_eq_tsum F R d.property θ hF hθ (hd d) (hf d)
  refine ⟨fun d ↦ (h d).1, fun d ↦ (h d).2.1, ?_⟩
  rw [ramificationPairing, Finset.smul_sum]
  exact Finset.sum_congr rfl fun d _ ↦ (h d).2.2

variable {C}

/-- On a fixed branch even the unweighted integrals agree. The two
families need not cover the same points of larger stabilizer order. -/
theorem BranchCoordinatePartition.tsum_eq (S : C.BranchCoordinatePartition D B)
    (hD : letI := C.finite
      D ∈ (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes)
    (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (hF : ∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (F ∘ C.proj) z)
    (hθ : ∀ z ∈ C.liftedOverlap C, θ z =
      (R (F (C.proj z))).compContinuousLinearMap (fderiv ℝ (F ∘ C.proj) z))
    (ht : ∀ i, ∀ p ∈ T.W i, DifferentiableAt ℝ (F ∘ T.inv i) p)
    (hs : ∀ i, ∀ p ∈ S.W i, DifferentiableAt ℝ (F ∘ S.inv i) p)
    (hf : Integrable fun p : V ↦ θ (B.symm p : E)
      (fun j ↦ (B.symm (complexFrame m j) : E))) :
    (∑' i, ∫ p in T.piece i, branchCoordinateDensity (T.inv i) F R p) =
      ∑' i, ∫ p in S.piece i, branchCoordinateDensity (S.inv i) F R p := by
  let := C.finite
  have hr : 1 < (Nat.card (linearFixingSubgroup C.ρ D) : ℝ) := by
    exact_mod_cast one_lt_card_linearFixingSubgroup C.ρ D hD
  have hn : 1 - 1 / (Nat.card (linearFixingSubgroup C.ρ D) : ℝ) ≠ 0 :=
    (sub_pos.mpr ((div_lt_one (lt_trans zero_lt_one hr)).mpr hr)).ne'
  apply smul_right_injective ℂ hn
  exact (T.integral_eq_tsum F R hD θ hF hθ ht hf).2.2.symm.trans
    (S.integral_eq_tsum F R hD θ hF hθ hs hf).2.2

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
