module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleCoverIntegral
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleTestPullback
public import LeanGeometry.Bridges.Kahler.TestComplexHessianChange
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleTransitionLevel
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Independence of the cover for the logarithmic Ricci pairing -/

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
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))
local notation "H" => (stabilizer Circle x.val)

/-- The complex Hessian of an invariant test form, weighted by a function on
the orbit space, transforms by the absolute real Jacobian of the chart action. -/
theorem smul_testDDC_action (F : Q → ℝ)
    {θ : 𝓓(C.liftedOverlap D, E [⋀^Fin (m + m)]→L[ℝ] ℂ)}
    (hθ : ∀ (g : H) (z : E), z ∈ C.liftedOverlap D →
      θ z = (θ (C.ρ g z)).compContinuousLinearMap ((C.ρ g).restrictScalars ℝ))
    (v : Fin (m + m + 2) → E) (g : H) {z : E} (hz : z ∈ C.liftedOverlap D) :
    F (C.proj z) • testDDC (C.liftedOverlap D) (m + m) θ z v =
      |((C.ρ g).restrictScalars ℝ).det| •
        (F (C.proj (C.ρ g z)) • testDDC (C.liftedOverlap D) (m + m) θ (C.ρ g z) v) := by
  have he : C.proj (C.ρ g z) = C.proj z :=
    Quotient.sound (orbitRel_apply.mpr ⟨g.val, (C.σ_equivariant z hz.1 g).symm⟩)
  have hi : (fderiv ℂ (C.ρ g) z).IsInvertible := by
    rw [(C.ρ g).fderiv, ContinuousLinearMap.isInvertible_iff_isUnit]
    exact (Group.isUnit g).map C.ρ
  have hr (a : E) : fderiv ℝ (C.ρ g) a = (C.ρ g).restrictScalars ℝ :=
    ((C.ρ g).hasFDerivAt.restrictScalars ℝ).fderiv
  rw [← hr z]
  refine smul_testDDC_pullback (f := F ∘ C.proj) (g := F ∘ C.proj) (by omega)
    (C.ρ g).contDiff.contDiffAt hi ?_ (congrArg F he.symm) v
  filter_upwards [(C.liftedOverlap D).isOpen.mem_nhds hz] with a ha
  rw [hr]
  exact hθ g a ha



open Set MeasureTheory
local notation "G" => (stabilizer Circle x'.val)
local notation "K" => 𝓘(ℂ, E)

/-- On a common overlap use the same function of the orbit to weight
both complex Hessians. The tests are invariant and agree under local
changes of lift. The two chart groups may have different orders. -/
theorem inv_card_smul_integral_smul_testDDC_eq [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (F : Q → ℝ)
    {θ : 𝓓(C.liftedOverlap D, E [⋀^Fin (m + m)]→L[ℝ] ℂ)}
    {η : 𝓓(D.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ)}
    (hθ : ∀ (h : H) (z : E), z ∈ C.liftedOverlap D →
      θ z = (θ (C.ρ h z)).compContinuousLinearMap ((C.ρ h).restrictScalars ℝ))
    (hη : ∀ (h : G) (z : E), z ∈ D.liftedOverlap C →
      η z = (η (D.ρ h z)).compContinuousLinearMap ((D.ρ h).restrictScalars ℝ))
    (he : ∀ (A : E → E) (z : E), z ∈ C.liftedOverlap D → A z ∈ D.liftedOverlap C →
      IsLocalDiffeomorphAt K K ω A z → (∀ᶠ y in 𝓝 z, C.proj y = D.proj (A y)) →
      θ z = (η (A z)).compContinuousLinearMap (fderiv ℝ A z))
    (v : Fin (m + m + 2) → E)
    (hf : Integrable (fun z ↦ F (C.proj z) • testDDC (C.liftedOverlap D) (m + m) θ z v))
    (hg : Integrable (fun z ↦ F (D.proj z) • testDDC (D.liftedOverlap C) (m + m) η z v)) :
    (Nat.card H : ℝ)⁻¹ • (∫ z, F (C.proj z) • testDDC (C.liftedOverlap D) (m + m) θ z v) =
    (Nat.card G : ℝ)⁻¹ • ∫ z, F (D.proj z) • testDDC (D.liftedOverlap C) (m + m) η z v := by
  refine C.inv_card_smul_integral_eq_of_local_change D hf hg ?_ ?_
    (fun h _ hz ↦ C.smul_testDDC_action D F hθ v h hz)
    (fun h _ hz ↦ D.smul_testDDC_action C F hη v h hz) ?_
  · intro z hz
    simp [(testDDC (C.liftedOverlap D) (m + m) θ).zero_on_compl hz]
  · intro z hz
    simp [(testDDC (D.liftedOverlap C) (m + m) η).zero_on_compl hz]
  intro z hz y hy hzy _
  obtain ⟨g, A, T, e, -, ha, -, hA, -, -, -, hl⟩ :=
    C.exists_equivariant_transition D hh hz hy hzy
  let Φ : PartialDiffeomorph K K E E ω := hA.localInverse.symm
  have hc := hA.contMDiffAt.continuousAt
  have hΦ : z ∈ Φ.source := hA.localInverse_mem_target
  have heq : (Φ : E → E) =ᶠ[𝓝 z] A := by
    filter_upwards [hA.localInverse.open_target.mem_nhds hA.localInverse_mem_target,
      hc (hA.localInverse_open_source.mem_nhds hA.localInverse_mem_source)] with p hp hp'
    exact (congrArg Φ (hA.localInverse_left_inv hp).symm).trans
      (hA.localInverse.left_inv hp')
  have hloc : ∀ᶠ p in 𝓝 z, IsLocalDiffeomorphAt K K ω Φ p := by
    filter_upwards [Φ.open_source.mem_nhds hΦ] with p hp
    exact PartialDiffeomorph.isLocalDiffeomorphAt K K ω Φ hp
  have hπ : ∀ᶠ p in 𝓝 z, C.proj p = D.proj (Φ p) := by
    filter_upwards [hl, heq] with p hp he'
    rw [he']
    exact hp.2.2.2.2.1
  have htest : ∀ᶠ p in 𝓝 z, θ p = (η (Φ p)).compContinuousLinearMap (fderiv ℝ Φ p) := by
    filter_upwards [hl, hloc, eventually_eventually_nhds.mpr hπ, heq] with p hp hd hp' hΦp
    have hmem : Φ p ∈ D.U := hΦp.symm ▸ hp.2.1
    have hq := hp'.self_of_nhds
    have hC : C.proj p ∈ C.V := C.image_proj ▸ mem_image_of_mem _ hp.1
    have hD : D.proj (Φ p) ∈ D.V := D.image_proj ▸ mem_image_of_mem _ hmem
    exact he Φ p ⟨hp.1, show C.proj p ∈ D.V from hq.symm ▸ hD⟩
      ⟨hmem, show D.proj (Φ p) ∈ C.V from hq ▸ hC⟩ hd hp'
  obtain ⟨N, hn, ho, hnz⟩ := mem_nhds_iff.mp (hloc.and (hπ.and htest))
  refine ⟨Φ, N, heq.self_of_nhds.trans ha, hc.congr heq.symm, ho.mem_nhds hnz, fun _ hp ↦ (hn hp).2.1, ?_⟩
  intro S hs hm hi
  refine setIntegral_smul_testDDC_pullback (θ := θ) (η := η)
    (f := F ∘ C.proj) (g := F ∘ D.proj) (by omega) hm hi
    (fun p hp ↦ (hn (hs hp)).1.contMDiffAt.contDiffAt.of_le (by simp)) ?_ ?_
    (fun p hp ↦ congrArg F (hn (hs hp)).2.1) v
  · intro p hp
    have h := (hn (hs hp)).1.isInvertible_mfderiv (by simp)
    rw [mfderiv_eq_fderiv] at h
    exact h
  · intro p hp
    filter_upwards [ho.mem_nhds (hs hp)] with q hq
    exact (hn hq).2.2

/-- The weak pairing of a logarithmic density is independent of both
the potential chart and the integrating chart after division by degree. -/
theorem inv_card_smul_integral_log_ramificationDensity_eq [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ u v, pullbackPairing w (fun y : X ↦ g • y) q b u v = w.val q b ![u, v])
    {θ : 𝓓(C.liftedOverlap D, E [⋀^Fin (m + m)]→L[ℝ] ℂ)}
    {η : 𝓓(D.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ)}
    (hθ : ∀ (h : H) (z : E), z ∈ C.liftedOverlap D →
      θ z = (θ (C.ρ h z)).compContinuousLinearMap ((C.ρ h).restrictScalars ℝ))
    (hη : ∀ (h : G) (z : E), z ∈ D.liftedOverlap C →
      η z = (η (D.ρ h z)).compContinuousLinearMap ((D.ρ h).restrictScalars ℝ))
    (he : ∀ (A : E → E) (z : E), z ∈ C.liftedOverlap D → A z ∈ D.liftedOverlap C →
      IsLocalDiffeomorphAt K K ω A z → (∀ᶠ y in 𝓝 z, C.proj y = D.proj (A y)) →
      θ z = (η (A z)).compContinuousLinearMap (fderiv ℝ A z))
    (v : Fin (m + m + 2) → E)
    :
    (Nat.card H : ℝ)⁻¹ • (∫ z, Real.log (C.ramificationDensity (C.proj z)) •
      testDDC (C.liftedOverlap D) (m + m) θ z v) =
    (Nat.card G : ℝ)⁻¹ • ∫ z, Real.log (D.ramificationDensity (D.proj z)) •
      testDDC (D.liftedOverlap C) (m + m) η z v := by
  obtain ⟨-, hf, hc⟩ := C.integral_log_ramificationDensity_smul_testDDC_eq D hh hp θ v
  have hg := (D.integral_log_ramificationDensity_smul_testDDC_eq C hh hp η v).1
  rw [← hc]
  exact C.inv_card_smul_integral_smul_testDDC_eq D hh
    (fun q ↦ Real.log (D.ramificationDensity q)) hθ hη he v hf hg

end IsPositiveForm.CircleQuotientChart
end LeanGeometry.Kahler
