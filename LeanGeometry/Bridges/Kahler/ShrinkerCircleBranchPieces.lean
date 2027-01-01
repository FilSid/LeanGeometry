module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchIntegral
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchParameters
import LeanGeometry.Analysis.IntegralPieces
import LeanGeometry.Bridges.Kahler.FormPullbackRestriction
import LeanGeometry.Bridges.Kahler.ShrinkerCircleTestPullback

/-! # Branch integrals in ordinary power charts -/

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

/-- Disjoint pieces in tangent coordinates, each read in one ordinary
power chart. Every branch orbit visible in any power chart occurs. -/
structure BranchPieces (D : Submodule ℂ E) (B : D ≃L[ℂ] V) where
  piece : ℕ → Set V
  chart : ℕ → C.BranchPowerChart D
  measurable : ∀ i, MeasurableSet (piece i)
  disjoint : Pairwise (Disjoint on piece)
  mem : ∀ i, ∀ p ∈ piece i, (B.symm p : E) ∈ (chart i).U
  inj : InjOn (fun p ↦ C.proj (B.symm p : E)) (⋃ i, piece i)
  ae : ∀ᵐ p : V, (B.symm p : E) ∈ C.U →
    ∃ y ∈ ⋃ i, piece i, C.proj (B.symm y : E) = C.proj (B.symm p : E)
  cover : ∀ (P : C.BranchPowerChart D) (p : V), (B.symm p : E) ∈ P.U →
    ∃ y ∈ ⋃ i, piece i, C.proj (B.symm y : E) = C.proj (B.symm p : E)

/-- The choice of power charts and pieces is independent of all tests. -/
theorem nonempty_branchPieces (D : Submodule ℂ E) (B : D ≃L[ℂ] V)
    (hD : letI := C.finite
      D ∈ (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes) :
    Nonempty (C.BranchPieces D B) := by
  let := C.finite
  let : Nonempty (C.branch D) := ⟨⟨_, C.center_mem_branch D⟩⟩
  obtain ⟨_, -, hd, he⟩ := C.exists_open_dense_branchPowerChart D hD
  obtain ⟨q, hq⟩ := hd.nonempty
  obtain ⟨P, -⟩ := he q hq
  obtain ⟨T, hm, hdis, -, hi, ha, hc, ht⟩ := C.exists_branch_pieces D B hD
  have exist (i : ℕ) : ∃ R : C.BranchPowerChart D, ∀ p ∈ T i, (B.symm p : E) ∈ R.U := by
    by_cases h : (T i).Nonempty
    · exact ht i h
    exact ⟨P, fun p hp ↦ (h ⟨p, hp⟩).elim⟩
  choose R hr using exist
  exact ⟨⟨T, R, hm, hdis, hr, hi, ha, hc⟩⟩

variable {C}
variable {D : Submodule ℂ (Fin (m + 1) → ℂ)} {B : D ≃L[ℂ] (Fin m → ℂ)}
    (S : C.BranchPieces D B)
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : orbitRel.Quotient Circle (hw.circleLevel u hgen t) → Y) (R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ)

/-- The integrand in the ordinary chart of the chosen piece. Only the
restriction of the ambient map to the parametrized branch is differentiated. -/
@[expose] noncomputable def BranchPieces.density (i : ℕ) (p : V) : ℂ :=
  let G := fun y : V ↦ F ((S.chart i).chart.symm (B.symm y : E))
  R (G p) (fun j ↦ fderiv ℝ G p (complexFrame m j))

/-- Tangential differentiation in ordinary coordinates recovers the
restriction of the lifted test even on the ramification locus. -/
theorem BranchPieces.density_eq
    (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (hF : ∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (F ∘ C.proj) z)
    (hθ : ∀ z ∈ C.liftedOverlap C, θ z =
      (R (F (C.proj z))).compContinuousLinearMap (fderiv ℝ (F ∘ C.proj) z))
    (i : ℕ) (p : V) (hp : p ∈ S.piece i) :
    S.density F R i p = θ (B.symm p : E) (fun j ↦ (B.symm (complexFrame m j) : E)) := by
  let L : V →L[ℝ] E := (D.subtypeL.comp B.symm.toContinuousLinearMap).restrictScalars ℝ
  have hz := S.mem i p hp
  have hu := (S.chart i).subset hz
  have ho : (B.symm p : E) ∈ C.liftedOverlap C :=
    ⟨hu, C.image_proj ▸ mem_image_of_mem _ hu⟩
  let G := fun y : V ↦ F ((S.chart i).chart.symm (B.symm y : E))
  have he : G =ᶠ[𝓝 p] (F ∘ C.proj) ∘ L := by
    filter_upwards [(L.continuous.continuousAt (x := p)) ((S.chart i).isOpen_U.mem_nhds hz)] with y hy
    exact congrArg F ((S.chart i).chart_symm_apply_of_mem (B.symm y) hy)
  rw [hθ _ ho]
  exact formPullback_eq_of_comp_eventuallyEq R L (hF _ ho) he (complexFrame m)

/-- The pieces parametrize exactly the union of the ordinary branch
patches. Coordinates on each piece are given by its own inverse chart. -/
theorem BranchPieces.bijOn
    (hD : letI := C.finite
      D ∈ (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes) :
    BijOn (fun p ↦ C.proj (B.symm p : E)) (⋃ i, S.piece i)
      (C.branch D ∩ ⋃ P : C.BranchPowerChart D, P.chart.source) := by
  refine ⟨?_, S.inj, ?_⟩
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    have hz := S.mem i p hi
    exact ⟨⟨_, ⟨(S.chart i).subset hz, (B.symm p).property⟩, rfl⟩,
      mem_iUnion.mpr ⟨S.chart i, mem_image_of_mem _ hz⟩⟩
  · rintro q ⟨hq, ho⟩
    obtain ⟨P, hp⟩ := mem_iUnion.mp ho
    obtain ⟨p, hm, rfl⟩ := (P.bijOn_chart_symm_branch B hD).2.2 ⟨hq, hp⟩
    dsimp only
    rw [P.chart_symm_apply_of_mem (B.symm p) hm]
    exact S.cover P p hm

/-- Each ordinary piece is integrable. Their integrals form an absolutely
convergent series with the normalized branch contribution as weighted sum. -/
theorem BranchPieces.integral_eq_tsum
    (hD : letI := C.finite
      D ∈ (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes)
    (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (hF : ∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (F ∘ C.proj) z)
    (hθ : ∀ z ∈ C.liftedOverlap C, θ z =
      (R (F (C.proj z))).compContinuousLinearMap (fderiv ℝ (F ∘ C.proj) z))
    (hf : Integrable fun p : V ↦ θ (B.symm p : E)
      (fun j ↦ (B.symm (complexFrame m j) : E))) :
    let r := Nat.card (linearFixingSubgroup C.ρ D)
    (∀ i, IntegrableOn (S.density F R i) (S.piece i)) ∧
      Summable (fun i ↦ ‖∫ p in S.piece i, S.density F R i p‖) ∧
      (Nat.card H : ℝ)⁻¹ • (((r : ℝ) - 1) •
        ∫ p : V, θ (B.symm p : E) (fun j ↦ (B.symm (complexFrame m j) : E))) =
        (1 - 1 / (r : ℝ)) • ∑' i, ∫ p in S.piece i, S.density F R i p := by
  intro r
  have ha := hasSum_setIntegral_of_eqOn (S.density F R) S.measurable S.disjoint hf
    (fun i p hp ↦ S.density_eq F R θ hF hθ i p hp)
  refine ⟨ha.1, ha.2.1, ?_⟩
  rw [ha.2.2.tsum_eq]
  have hs : (⋃ i, S.piece i) ⊆ {p | (B.symm p : E) ∈ C.U} :=
    iUnion_subset fun i p hp ↦ (S.chart i).subset (S.mem i p hp)
  refine C.integral_eq_setIntegral_of_injOn_branch_proj D B hD (MeasurableSet.iUnion S.measurable)
    hs S.inj S.ae θ ?_ hf
  intro g z hz
  exact C.testForm_pullback_action C F R hF hθ g z ⟨hz, C.image_proj ▸ mem_image_of_mem _ hz⟩

variable (C)

/-- For an ambient representative of a compactly supported test, the
ramification pairing is a finite sum of ordinary branch integrals.
Every choice of pieces works, independently on each hyperplane. -/
theorem ramificationPairing_eq_tsum
    (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (hF : ∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (F ∘ C.proj) z)
    (hθ : ∀ z ∈ C.liftedOverlap C, θ z =
      (R (F (C.proj z))).compContinuousLinearMap (fderiv ℝ (F ∘ C.proj) z)) :
    letI := C.finite
    let b := ramificationCoordinates C.ρ C.injective
    ∀ T : ∀ d : (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes, C.BranchPieces d.val (b d).tangentEquiv,
      (∀ d i, IntegrableOn ((T d).density F R i) ((T d).piece i)) ∧
      (∀ d, Summable (fun i ↦ ‖∫ p in (T d).piece i, (T d).density F R i p‖)) ∧
      C.ramificationPairing θ =
        ∑ d, (1 - 1 / (Nat.card (linearFixingSubgroup C.ρ d.val) : ℝ)) •
          ∑' i, ∫ p in (T d).piece i, (T d).density F R i p := by
  let := C.finite
  intro b T
  have hf := (integral_log_normSq_ramificationProduct_smul_testDDC C.ρ b θ).2.1
  have h := fun d ↦ (T d).integral_eq_tsum F R d.property θ hF hθ (hf d)
  refine ⟨fun d ↦ (h d).1, fun d ↦ (h d).2.1, ?_⟩
  rw [ramificationPairing, Finset.smul_sum]
  exact Finset.sum_congr rfl fun d _ ↦ (h d).2.2

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
