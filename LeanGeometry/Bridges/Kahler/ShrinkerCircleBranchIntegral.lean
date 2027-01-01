module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRicciPairings
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchSelector
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleFiberMultiplicity
import LeanGeometry.Geometry.Complex.TangentRepresentation
import LeanGeometry.Bridges.Kahler.TangentFormJacobian
import LeanGeometry.Bridges.Kahler.FiniteLinearSelector
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Normalized ramification integrals on representatives of the branch orbits -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction MeasureTheory Set
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (n - 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)
variable {m : ℕ}
local notation "V" => (Fin m → ℂ)
/-- If a set of tangent representatives meets the orbit over a point just
once, the group elements taking the point to this set form one coset of
its stabilizer. The action in tangent coordinates can have a kernel. -/
theorem card_tangent_translates_mem
    (D : Submodule ℂ E) (B : D ≃L[ℂ] V) (τ : ContRepresentation ℂ H V)
    (he : ∀ g z, (B.symm (τ g z) : E) = C.ρ g (B.symm z : E))
    {S : Set V} (hs : S ⊆ {p | (B.symm p : E) ∈ C.U})
    (hi : InjOn (fun p ↦ C.proj (B.symm p : E)) S)
    {p : V} (hp : (B.symm p : E) ∈ C.U)
    (hc : ∃ y ∈ S, C.proj (B.symm y : E) = C.proj (B.symm p : E)) :
    Nat.card {g : H // τ g p ∈ S} =
      Nat.card ((ContRepresentation.toRepresentation ℂ H V τ).stabilizer p) := by
  obtain ⟨y, hy, hq⟩ := hc
  obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact hq)
  obtain ⟨k, -, hk⟩ := (C.smul_eq_iff _ hp _ (hs hy) g).mp hg
  have hkp : τ k p = y := B.symm.injective (Subtype.ext ((he k p).trans hk))
  have hmem (j : H) : τ j p ∈ S ↔ τ j p = y := by
    refine ⟨fun h ↦ hi h hy ?_, fun h ↦ h.symm ▸ hy⟩
    change C.proj (B.symm (τ j p) : E) = C.proj (B.symm y : E)
    rw [he, hq]
    exact Quotient.sound (orbitRel_apply.mpr ⟨j.val, (C.σ_equivariant _ hp j).symm⟩)
  have hinj : Function.Injective (τ k) := by
    have hl : Function.LeftInverse (τ k⁻¹) (τ k) := by
      intro z
      simpa only [inv_inv] using ContRepresentation.apply_inv_apply ℂ V τ k⁻¹ z
    exact hl.injective
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulLeft k) ?_)
  intro j
  change τ j p = p ↔ τ (k * j) p ∈ S
  rw [hmem, ← hkp, map_mul]
  exact hinj.eq_iff.symm

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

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
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)

local notation "V" => (Fin m → ℂ)

private theorem invariant_on_whole_space
    (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (ht : ∀ (g : H) (z : E), z ∈ C.U →
      θ z = (θ (C.ρ g z)).compContinuousLinearMap ((C.ρ g).restrictScalars ℝ))
    (g : H) (z : E) :
    θ z = (θ (C.ρ g z)).compContinuousLinearMap ((C.ρ g).restrictScalars ℝ) := by
  by_cases hz : z ∈ C.U
  · exact ht g z hz
  let : SMul H (Fin (m + 2 - 1) → ℂ) := (linearSliceAction C.ρ).toSMul
  have hy : C.ρ g z ∉ C.U := by
    intro h
    have hm : C.ρ g⁻¹ (C.ρ g z) ∈ C.U := C.U.smul_mem' g⁻¹ h
    apply hz
    simpa only [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
      one_apply_eq_self] using hm
  rw [θ.zero_on_compl (fun h ↦ hz h.1), θ.zero_on_compl (fun h ↦ hy h.1)]
  rfl

/-- Any measurable choice of one representative over almost every
tangent point computes the same normalized branch integral. -/
theorem integral_eq_setIntegral_of_injOn_branch_proj
    (D : Submodule ℂ E) (B : D ≃L[ℂ] V)
    (hD : letI := C.finite
      D ∈ (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes)
    {S : Set V} (hm : MeasurableSet S) (hs : S ⊆ {p | (B.symm p : E) ∈ C.U})
    (hi : InjOn (fun p ↦ C.proj (B.symm p : E)) S)
    (hc : ∀ᵐ p : V, (B.symm p : E) ∈ C.U →
      ∃ y ∈ S, C.proj (B.symm y : E) = C.proj (B.symm p : E)) :
    let r := Nat.card (linearFixingSubgroup C.ρ D)
      ∀ θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ),
        (∀ (g : H) (z : E), z ∈ C.U →
          θ z = (θ (C.ρ g z)).compContinuousLinearMap ((C.ρ g).restrictScalars ℝ)) →
        let f := fun p : V ↦ θ (B.symm p : E) (fun i ↦ (B.symm (complexFrame m i) : E))
        Integrable f → (Nat.card H : ℝ)⁻¹ • (((r : ℝ) - 1) • (∫ p, f p)) =
          (1 - 1 / (r : ℝ)) • ∫ p in S, f p := by
  let := C.finite
  intro r
  obtain ⟨τ, he⟩ := exists_tangentRepresentation C.ρ hD B
  intro θ ht f hf
  refine inv_card_smul_integral_eq_one_sub_inv_smul_setIntegral τ hm hf
    (tangentForm_eq_abs_det_smul C.ρ τ B θ he (C.invariant_on_whole_space θ ht))
    (Nat.card_pos) ?_
  filter_upwards [ae_stabilizer_tangentRepresentation C.ρ B he, hc] with p h hmem
  intro hn
  have hx : (B.symm p : E) ∈ C.U := by
    by_contra h'
    apply hn
    unfold f
    rw [θ.zero_on_compl (fun hh ↦ h' hh.1)]
    rfl
  rw [C.card_tangent_translates_mem D B τ he hs hi hx (hmem hx), h]

/-- A measurable piece of the reflecting hyperplane represents almost every
branch orbit exactly once. Its choice is independent of the test. Each point
of the piece has an ordinary power chart. -/
theorem exists_setIntegral_branch_representatives
    (D : Submodule ℂ E) (B : D ≃L[ℂ] V)
    (hD : letI := C.finite
      D ∈ (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes) :
    let π := fun p : V ↦ C.proj (B.symm p : E)
    let r := Nat.card (linearFixingSubgroup C.ρ D)
    ∃ S : Set V, MeasurableSet S ∧ S ⊆ {p | (B.symm p : E) ∈ C.U} ∧ InjOn π S ∧
      (∀ᵐ p : V, (B.symm p : E) ∈ C.U → ∃ y ∈ S, π y = π p) ∧
      (∀ p ∈ S, ∃ P : C.BranchPowerChart D, (B.symm p : E) ∈ P.U) ∧
      ∀ θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ),
        (∀ (g : H) (z : E), z ∈ C.U →
          θ z = (θ (C.ρ g z)).compContinuousLinearMap ((C.ρ g).restrictScalars ℝ)) →
        let f := fun p : V ↦ θ (B.symm p : E) (fun i ↦ (B.symm (complexFrame m i) : E))
        Integrable f → (Nat.card H : ℝ)⁻¹ • (((r : ℝ) - 1) • (∫ p, f p)) =
          (1 - 1 / (r : ℝ)) • ∫ p in S, f p := by
  let := C.finite
  intro π r
  obtain ⟨S, hm, hs, hi, hc, hp⟩ := C.exists_measurableSet_injOn_branch_proj D B hD
  exact ⟨S, hm, hs, hi, hc, hp,
    C.integral_eq_setIntegral_of_injOn_branch_proj D B hD hm hs hi hc⟩

/-- On each selected power chart the orbit has the actual generic order
and the ordinary tangential coordinate is the original point of the
hyperplane. -/
theorem branch_order_and_coordinates (D : Submodule ℂ E)
    (hD : letI := C.finite
      D ∈ (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes)
    (P : C.BranchPowerChart D) (z : D) (hz : (z : E) ∈ P.U) :
    Nat.card (orbitStabilizer (C.proj (z : E))) = Nat.card (linearFixingSubgroup C.ρ D) ∧
      (P.e ⟨C.proj (z : E), mem_image_of_mem _ hz⟩).val = (0, z) := by
  let := C.finite
  have hb : C.proj (z : E) ∈ C.branch D := ⟨z.val, ⟨P.subset hz, z.property⟩, rfl⟩
  have hs := (P.orbitStabilizer_eq hD ⟨C.proj (z : E), mem_image_of_mem _ hz⟩).1 hb
  refine ⟨(congrArg (fun L : Subgroup Circle ↦ Nat.card L) hs).trans
    (Subgroup.card_map_of_injective (H).subtype_injective), ?_⟩
  have he := P.e_proj ⟨z.val, hz⟩
  simpa only [ReflectionCoordinates.powerMap, P.B.map_subtype, zero_pow Nat.card_pos.ne'] using he

/-- All branch terms at once. Representatives and local power charts are
chosen before the compactly supported invariant test. -/
theorem exists_ramificationPairing_eq_sum_setIntegral :
    letI := C.finite
    let B := ramificationCoordinates C.ρ C.injective
    let π := fun d (p : V) ↦ C.proj ((B d).tangentEquiv.symm p : E)
    ∃ S : ((ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes) → Set V,
      (∀ d, MeasurableSet (S d) ∧ S d ⊆ {p | ((B d).tangentEquiv.symm p : E) ∈ C.U} ∧
        InjOn (π d) (S d) ∧
        (∀ᵐ p : V, ((B d).tangentEquiv.symm p : E) ∈ C.U →
          ∃ y ∈ S d, π d y = π d p) ∧
        ∀ p ∈ S d, Nat.card (orbitStabilizer (π d p)) = Nat.card (linearFixingSubgroup C.ρ d.val) ∧
          ∃ (P : C.BranchPowerChart d.val) (hz : ((B d).tangentEquiv.symm p : E) ∈ P.U),
            (P.e ⟨π d p, mem_image_of_mem _ hz⟩).val = (0, (B d).tangentEquiv.symm p)) ∧
      ∀ θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ),
        (∀ (g : H) (z : E), z ∈ C.U →
          θ z = (θ (C.ρ g z)).compContinuousLinearMap ((C.ρ g).restrictScalars ℝ)) →
        C.ramificationPairing θ =
          ∑ d, (1 - 1 / (Nat.card (linearFixingSubgroup C.ρ d.val) : ℝ)) •
            ∫ p in S d, θ ((B d).tangentEquiv.symm p : E)
              (fun i ↦ ((B d).tangentEquiv.symm (complexFrame m i) : E)) := by
  let := C.finite
  intro B π
  have h (d : (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes) :=
    C.exists_setIntegral_branch_representatives d.val (B d).tangentEquiv d.property
  choose S hm hs hi hc hp he using h
  refine ⟨S, fun d ↦ ⟨hm d, hs d, hi d, hc d, ?_⟩, ?_⟩
  · intro p hps
    obtain ⟨P, hz⟩ := hp d p hps
    have hr := C.branch_order_and_coordinates d.val d.property P ((B d).tangentEquiv.symm p) hz
    exact ⟨hr.1, P, hz, hr.2⟩
  intro θ ht
  have hf := (integral_log_normSq_ramificationProduct_smul_testDDC C.ρ B θ).2.1
  rw [ramificationPairing, Finset.smul_sum]
  exact Finset.sum_congr rfl fun d _ ↦ he d θ ht (hf d)

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
