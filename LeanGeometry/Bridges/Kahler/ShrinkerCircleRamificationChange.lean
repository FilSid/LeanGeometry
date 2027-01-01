module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleChangeOfCover
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleReducedRicciTransition
public import LeanGeometry.Bridges.Kahler.PairedWedgeChange
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleReducedRicciTest
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Independence of the smooth and ramification integrals under change of cover -/

public section
namespace LeanGeometry.Kahler

open Filter TopologicalSpace
open scoped Distributions Topology

namespace IsPositiveForm.CircleQuotientChart

open KAWA MulAction
open scoped Manifold ContDiff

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

open Set MeasureTheory
open ContinuousAlternatingMap (pairedWedge)
local notation "μ" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
local notation "G" => (stabilizer Circle x'.val)
local notation "K" => 𝓘(ℂ, E)

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ u v, pullbackPairing w (fun y : X ↦ g • y) q b u v = w.val q b ![u, v])
    {θ : 𝓓(C.liftedOverlap D, (Fin (m + 1) → ℂ) [⋀^Fin (m + m)]→L[ℝ] ℂ)}
    {η : 𝓓(D.liftedOverlap C, (Fin (m + 1) → ℂ) [⋀^Fin (m + m)]→L[ℝ] ℂ)}
    (hθ : ∀ (h : (stabilizer Circle x.val)) (z : (Fin (m + 1) → ℂ)), z ∈ C.liftedOverlap D →
      θ z = (θ (C.ρ h z)).compContinuousLinearMap ((C.ρ h).restrictScalars ℝ))
    (hη : ∀ (h : (stabilizer Circle x'.val)) (z : (Fin (m + 1) → ℂ)), z ∈ D.liftedOverlap C →
      η z = (η (D.ρ h z)).compContinuousLinearMap ((D.ρ h).restrictScalars ℝ))
    (he : ∀ (A : (Fin (m + 1) → ℂ) → (Fin (m + 1) → ℂ)) (z : (Fin (m + 1) → ℂ)), z ∈ C.liftedOverlap D → A z ∈ D.liftedOverlap C →
      IsLocalDiffeomorphAt 𝓘(ℂ, (Fin (m + 1) → ℂ)) 𝓘(ℂ, (Fin (m + 1) → ℂ)) ω A z → (∀ᶠ y in 𝓝 z, C.proj y = D.proj (A y)) →
      θ z = (η (A z)).compContinuousLinearMap (fderiv ℝ A z))

include hh hp hθ in
private theorem pairedWedge_reducedRicci_action
    (v : Fin (2 + (m + m)) → E) (g : H) {z : E} (hz : z ∈ C.liftedOverlap D) :
    pairedWedge μ (μ).continuous₂ (C.reducedRicci z) (θ z) v =
      |((C.ρ g).restrictScalars ℝ).det| •
        pairedWedge μ (μ).continuous₂ (C.reducedRicci (C.ρ g z)) (θ (C.ρ g z)) v := by
  have hi : (fderiv ℂ (C.ρ g) z).IsInvertible := by
    rw [(C.ρ g).fderiv, ContinuousLinearMap.isInvertible_iff_isUnit]
    exact (Group.isUnit g).map C.ρ
  have hr : fderiv ℝ (C.ρ g) z = (C.ρ g).restrictScalars ℝ :=
    ((C.ρ g).hasFDerivAt.restrictScalars ℝ).fderiv
  rw [← hr]
  refine pairedWedge_pullback (W := C.reducedRicci) (W' := C.reducedRicci) (θ := θ) (η := θ)
    (by omega) (C.ρ g).contDiff.contDiffAt hi ?_ ?_ v
  · rw [hr]
    exact C.reducedRicci_invariant hh hp hz.1 g
  · rw [hr]
    exact hθ g z hz

include hh hp hθ hη he

/-- The reduced Ricci integrals against compatible tests agree after division
by the respective chart degrees. -/
theorem inv_card_smul_integral_pairedWedge_reducedRicci_eq
    (v : Fin (m + m + 2) → E) :
    let b := v ∘ Fin.cast (Nat.add_comm 2 (m + m))
    (Nat.card H : ℝ)⁻¹ • (∫ z, pairedWedge μ (μ).continuous₂ (C.reducedRicci z) (θ z) b) =
    (Nat.card G : ℝ)⁻¹ • ∫ z, pairedWedge μ (μ).continuous₂ (D.reducedRicci z) (η z) b := by
  intro b
  have hf := (C.integral_neg_log_det_reducedMatrix_smul_testDDC D θ v).2.1
  have hg := (D.integral_neg_log_det_reducedMatrix_smul_testDDC C η v).2.1
  refine C.inv_card_smul_integral_eq_of_local_change D hf hg ?_ ?_
    (fun h _ hz ↦ C.pairedWedge_reducedRicci_action D hh hp hθ b h hz)
    (fun h _ hz ↦ D.pairedWedge_reducedRicci_action C hh hp hη b h hz) ?_
  · intro z hz
    simp [θ.zero_on_compl hz]
  · intro z hz
    simp [η.zero_on_compl hz]
  intro z hz y hy hzy _
  obtain ⟨A, ha, hA, hl⟩ := C.exists_reducedRicci_transition D hh hp hz hy hzy
  have hπ : ∀ᶠ p in 𝓝 z, C.proj p = D.proj (A p) := hl.mono fun _ h ↦ h.2.2.1
  have ht : ∀ᶠ p in 𝓝 z, θ p = (η (A p)).compContinuousLinearMap (fderiv ℝ A p) := by
    filter_upwards [hl, hA.eventually, eventually_eventually_nhds.mpr hπ] with p h hd heq
    have hC : C.proj p ∈ C.V := C.image_proj ▸ mem_image_of_mem _ h.1
    have hD : D.proj (A p) ∈ D.V := D.image_proj ▸ mem_image_of_mem _ h.2.1
    have hq := heq.self_of_nhds
    exact he A p ⟨h.1, show C.proj p ∈ D.V from hq.symm ▸ hD⟩
      ⟨h.2.1, show D.proj (A p) ∈ C.V from hq ▸ hC⟩ hd heq
  obtain ⟨N, hn, ho, hnz⟩ := mem_nhds_iff.mp (hA.eventually.and (hl.and ht))
  refine ⟨A, N, ha, hA.contMDiffAt.continuousAt, ho.mem_nhds hnz,
    fun _ h ↦ (hn h).2.1.2.2.1, ?_⟩
  intro S hs hm hi
  refine setIntegral_pairedWedge_pullback (W := C.reducedRicci) (W' := D.reducedRicci)
    (θ := θ) (η := η) (by omega) hm hi
    (fun p h ↦ (hn (hs h)).1.contMDiffAt.contDiffAt.of_le (by simp)) ?_
    (fun p h ↦ (hn (hs h)).2.1.2.2.2) (fun p h ↦ (hn (hs h)).2.2) b
  intro p h
  have hd := (hn (hs h)).1.isInvertible_mfderiv (by simp)
  rw [mfderiv_eq_fderiv] at hd
  exact hd

/-- The weighted sum over the full reflecting arrangement is independent
of the integrating chart after division by degree. The test support can
meet any number of reflecting hyperplanes. -/
theorem inv_card_smul_sum_integral_ramification_eq :
    letI := C.finite
    letI := D.finite
    let B := ramificationCoordinates C.ρ C.injective
    let B' := ramificationCoordinates D.ρ D.injective
    (Nat.card H : ℝ)⁻¹ •
      (∑ d, ((Nat.card (linearFixingSubgroup C.ρ d.val) : ℝ) - 1) •
        ∫ p : Fin m → ℂ, θ ((B d).tangentEquiv.symm p : E)
          (fun i ↦ ((B d).tangentEquiv.symm (complexFrame m i) : E))) =
    (Nat.card G : ℝ)⁻¹ •
      (∑ d, ((Nat.card (linearFixingSubgroup D.ρ d.val) : ℝ) - 1) •
        ∫ p : Fin m → ℂ, η ((B' d).tangentEquiv.symm p : E)
          (fun i ↦ ((B' d).tangentEquiv.symm (complexFrame m i) : E))) := by
  let := C.finite
  let := D.finite
  intro B B'
  let v := complexFrame (m + 1) ∘ Fin.cast (Eq.symm (add_add_add_comm m 1 m 1))
  have h := C.inv_card_smul_integral_log_ramificationDensity_eq D hh hp hθ hη he v
  have hc := C.integral_log_ramificationDensity_smul_testDDC_reducedRicci D hh hp θ
  have hd := D.integral_log_ramificationDensity_smul_testDDC_reducedRicci C hh hp η
  have h₁ := C.integral_log_ramificationDensity_smul_testDDC_eq D hh hp θ v
  have h₂ := D.integral_log_ramificationDensity_smul_testDDC_eq C hh hp η v
  have hs := C.inv_card_smul_integral_pairedWedge_reducedRicci_eq D hh hp hθ hη he v
  rw [← h₁.2.2, ← h₂.2.2, hc.2.2.2, hd.2.2.2, smul_add, smul_add, hs] at h
  have heq := add_left_cancel h
  rw [smul_comm _ (2 * Real.pi), smul_comm (Nat.card G : ℝ)⁻¹ (2 * Real.pi)] at heq
  exact smul_right_injective ℂ (by positivity : (2 : ℝ) * Real.pi ≠ 0) heq

end IsPositiveForm.CircleQuotientChart
end LeanGeometry.Kahler
