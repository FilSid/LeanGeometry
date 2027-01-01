module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchExceptional
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchRestriction
import LeanGeometry.Bridges.Kahler.TangentChangeOfVariablesAE
import LeanGeometry.Bridges.Kahler.TangentHolomorphicPullback
import LeanGeometry.Bridges.Kahler.ShrinkerCircleTestPullback
import LeanGeometry.Bridges.Kahler.FormPullbackRestriction

/-! # Integrating across exceptional stabilizers in ordinary branch coordinates -/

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

variable (D : Submodule ℂ (Fin (m + 1) → ℂ)) (B : D ≃L[ℂ] (Fin m → ℂ))
    {U : Set (orbitRel.Quotient Circle (hw.circleLevel u hgen t))} {W : Set (Fin m → ℂ)}
    (L : orbitRel.Quotient Circle (hw.circleLevel u hgen t) → (Fin m → ℂ))
    (ι : (Fin m → ℂ) → orbitRel.Quotient Circle (hw.circleLevel u hgen t))
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : orbitRel.Quotient Circle (hw.circleLevel u hgen t) → Y)
    (R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ)

/-- The density in an ordinary branch coordinate after pulling an
ambient test back by the inverse parametrization. -/
@[expose] noncomputable def branchCoordinateDensity (p : V) : ℂ :=
  R ((F ∘ ι) p) (fun j ↦ fderiv ℝ (F ∘ ι) p (complexFrame m j))

/-- The pullback to tangent parameters is the ordinary coordinate density
times the real Jacobian, even if the derivative is singular. -/
theorem tangent_density_in_coordinate
    (hu : IsOpen U) (hL : BijOn L (C.branch D ∩ U) W)
    (hi : LeftInvOn ι L (C.branch D ∩ U))
    (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (hF : ∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (F ∘ C.proj) z)
    (hθ : ∀ z ∈ C.liftedOverlap C, θ z =
      (R (F (C.proj z))).compContinuousLinearMap (fderiv ℝ (F ∘ C.proj) z))
    (hd : ∀ p ∈ W, DifferentiableAt ℝ (F ∘ ι) p)
    (p : V) (hp : (B.symm p : E) ∈ C.U) (hp' : C.proj (B.symm p : E) ∈ U)
    (ha : DifferentiableAt ℂ (fun y : V ↦ L (C.proj (B.symm y : E))) p) :
    let A := fun y : V ↦ L (C.proj (B.symm y : E))
    θ (B.symm p : E) (fun j ↦ (B.symm (complexFrame m j) : E)) =
      |((fderiv ℂ A p).restrictScalars ℝ).det| •
        branchCoordinateDensity ι F R (A p) := by
  intro A
  let J : V →L[ℝ] E := (D.subtypeL.comp B.symm.toContinuousLinearMap).restrictScalars ℝ
  have ho : (B.symm p : E) ∈ C.liftedOverlap C :=
    ⟨hp, C.image_proj ▸ mem_image_of_mem _ hp⟩
  have hc : ContinuousAt (C.proj ∘ J) p :=
    (C.continuousOn_proj.continuousAt (x := J p) (C.isOpen_U.mem_nhds hp)).comp (f := J)
      (J.continuous.continuousAt (x := p))
  have he : (F ∘ C.proj) ∘ J =ᶠ[𝓝 p] (F ∘ ι) ∘ A := by
    filter_upwards [hc (hu.mem_nhds hp'),
      (J.continuous.continuousAt (x := p)) (C.isOpen_U.mem_nhds hp)] with y hy hy'
    exact congrArg F (hi (show C.proj (J y) ∈ C.branch D ∩ U from
      ⟨⟨_, ⟨hy', (B.symm y).property⟩, rfl⟩, hy⟩)).symm
  rw [hθ _ ho]
  refine (formPullback_eq_of_comp_eventuallyEq R J (F := F ∘ C.proj) (p := p)
    (hF _ ho) EventuallyEq.rfl (complexFrame m)).symm.trans ?_
  exact formPullback_eq_abs_det_smul_of_hasFDerivAt R ha.hasFDerivAt
    (hd _ (hL.mapsTo ⟨⟨_, ⟨hp, (B.symm p).property⟩, rfl⟩, hp'⟩)) he

/-- Representatives of the generic stratum need only cover almost
every point in an ordinary coordinate. The exceptional image is null. -/
theorem BranchPieces.ae_image_branch_coordinate
    {C : hw.CircleQuotientChart u hgen t x} {D : Submodule ℂ E} {B : D ≃L[ℂ] V}
    (S : C.BranchPieces D B)
    (hD : letI := C.finite
      D ∈ (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes)
    (hu : IsOpen U) (hL : BijOn L (C.branch D ∩ U) W)
    (hl : ∀ p : V, (B.symm p : E) ∈ C.U → C.proj (B.symm p : E) ∈ U →
      DifferentiableAt ℝ (fun y ↦ L (C.proj (B.symm y : E))) p) :
    let π := fun p : V ↦ C.proj (B.symm p : E)
    let Z := (⋃ i, S.piece i) ∩ π ⁻¹' U
    MeasurableSet Z ∧ InjOn (L ∘ π) Z ∧ (L ∘ π) '' Z =ᵐ[MeasureTheory.volume] W := by
  intro π Z
  obtain ⟨hm, hb⟩ := S.bijOn_inter hD hu
  have hs : MapsTo π Z (C.branch D ∩ U) := fun _ h ↦ (hb.mapsTo h).1
  refine ⟨hm, hL.injOn.comp hb.injOn hs, ae_eq_set.mpr ⟨?_, ?_⟩⟩
  · rw [sdiff_eq_empty.mpr ((hL.mapsTo.comp hs).image_subset), measure_empty]
  refine measure_mono_null ?_ (C.volume_image_branch_exceptional D B hD U L hl)
  rintro y ⟨hy, he⟩
  obtain ⟨q, hq, rfl⟩ := hL.surjOn hy
  refine ⟨q, ⟨hq, ?_⟩, rfl⟩
  intro ho
  obtain ⟨p, hp, rfl⟩ := hb.surjOn ⟨hq, ho⟩
  exact he ⟨p, hp, rfl⟩

/-- Compute one normalized branch term in an ordinary coordinate. The
coordinate is holomorphic on the lifted hyperplane and may have critical
points there. Its domain can meet the larger stabilizer locus. -/
theorem integral_branch_eq_setIntegral_coordinate
    (hD : letI := C.finite
      D ∈ (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes)
    (hu : IsOpen U) (hL : BijOn L (C.branch D ∩ U) W)
    (hi : LeftInvOn ι L (C.branch D ∩ U))
    (hl : ∀ p : V, (B.symm p : E) ∈ C.U → C.proj (B.symm p : E) ∈ U →
      DifferentiableAt ℂ (fun y ↦ L (C.proj (B.symm y : E))) p)
    (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (hF : ∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (F ∘ C.proj) z)
    (hθ : ∀ z ∈ C.liftedOverlap C, θ z =
      (R (F (C.proj z))).compContinuousLinearMap (fderiv ℝ (F ∘ C.proj) z))
    (hd : ∀ p ∈ W, DifferentiableAt ℝ (F ∘ ι) p)
    (hzero : ∀ p : V, (B.symm p : E) ∈ C.U → C.proj (B.symm p : E) ∉ U →
      θ (B.symm p : E) (fun j ↦ (B.symm (complexFrame m j) : E)) = 0)
    (hf : Integrable fun p : V ↦ θ (B.symm p : E)
      (fun j ↦ (B.symm (complexFrame m j) : E))) :
    let r := Nat.card (linearFixingSubgroup C.ρ D)
    IntegrableOn (branchCoordinateDensity ι F R) W ∧
      (Nat.card H : ℝ)⁻¹ • (((r : ℝ) - 1) •
        ∫ p : V, θ (B.symm p : E) (fun j ↦ (B.symm (complexFrame m j) : E))) =
        (1 - 1 / (r : ℝ)) • ∫ y in W, branchCoordinateDensity ι F R y := by
  intro r
  let π := fun p : V ↦ C.proj (B.symm p : E)
  let A := L ∘ π
  obtain ⟨S⟩ := C.nonempty_branchPieces D B hD
  have hs : (⋃ i, S.piece i) ⊆ {p | (B.symm p : E) ∈ C.U} :=
    iUnion_subset fun i p hp ↦ (S.chart i).subset (S.mem i p hp)
  obtain ⟨hm, hinj, hae⟩ := S.ae_image_branch_coordinate L hD hu hL
    (fun p hp hu ↦ (hl p hp hu).restrictScalars ℝ)
  have hchange := integrableOn_and_setIntegral_eq_of_ae_image
    (A' := fun p ↦ (fderiv ℂ A p).restrictScalars ℝ) (g := branchCoordinateDensity ι F R) hm
    (fun p hp ↦ ((hl p (hs hp.1) hp.2).hasFDerivAt.restrictScalars ℝ))
    hinj hae (fun p hp ↦ C.tangent_density_in_coordinate D B L ι F R hu hL hi θ hF hθ hd
      p (hs hp.1) hp.2 (hl p (hs hp.1) hp.2)) hf.integrableOn
  refine ⟨hchange.1, ?_⟩
  rw [hchange.2, S.setIntegral_inter_eq U hzero]
  refine C.integral_eq_setIntegral_of_injOn_branch_proj D B hD (MeasurableSet.iUnion S.measurable)
    hs S.inj S.ae θ ?_ hf
  intro g z hz
  exact C.testForm_pullback_action C F R hF hθ g z ⟨hz, C.image_proj ▸ mem_image_of_mem _ hz⟩

/-- A coordinate is needed only near the support on its own branch.
Integrate over the entire parameter domain, with the generic coefficient
even when stabilizer orders jump. -/
theorem ramificationPairing_eq_sum_coordinate
    (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (hF : ∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (F ∘ C.proj) z)
    (hθ : ∀ z ∈ C.liftedOverlap C, θ z =
      (R (F (C.proj z))).compContinuousLinearMap (fderiv ℝ (F ∘ C.proj) z)) :
    letI := C.finite
    let I := ↥(ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes
    let b := fun d : I ↦ (ramificationCoordinates C.ρ C.injective d).tangentEquiv
    ∀ (U : I → Set Q) (W : I → Set V) (L : I → Q → V) (ι : I → V → Q),
      (∀ d, IsOpen (U d)) →
      (∀ d, BijOn (L d) (C.branch d.val ∩ U d) (W d)) →
      (∀ d, LeftInvOn (ι d) (L d) (C.branch d.val ∩ U d)) →
      (∀ d (p : V), ((b d).symm p : E) ∈ C.U → C.proj ((b d).symm p : E) ∈ U d →
        DifferentiableAt ℂ (fun y ↦ L d (C.proj ((b d).symm y : E))) p) →
      (∀ d, ∀ p ∈ W d, DifferentiableAt ℝ (F ∘ ι d) p) →
      (∀ d (p : V), ((b d).symm p : E) ∈ C.U → C.proj ((b d).symm p : E) ∉ U d →
        θ ((b d).symm p : E) (fun j ↦ ((b d).symm (complexFrame m j) : E)) = 0) →
      (∀ d, IntegrableOn (branchCoordinateDensity (ι d) F R) (W d)) ∧
        C.ramificationPairing θ =
          ∑ d, (1 - 1 / (Nat.card (linearFixingSubgroup C.ρ d.val) : ℝ)) •
            ∫ y in W d, branchCoordinateDensity (ι d) F R y := by
  let := C.finite
  intro I b U W L ι hu hL hi hl hd hz
  have hf := (integral_log_normSq_ramificationProduct_smul_testDDC C.ρ
    (ramificationCoordinates C.ρ C.injective) θ).2.1
  have h (d : I) := C.integral_branch_eq_setIntegral_coordinate d.val (b d) (L d) (ι d)
    F R d.property (hu d) (hL d) (hi d) (hl d) θ hF hθ (hd d) (hz d) (hf d)
  refine ⟨fun d ↦ (h d).1, ?_⟩
  rw [ramificationPairing, Finset.smul_sum]
  exact Finset.sum_congr rfl fun d _ ↦ (h d).2

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
