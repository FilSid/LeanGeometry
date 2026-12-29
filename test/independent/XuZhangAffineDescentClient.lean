module

import LeanGeometry.Geometry.Kahler.SubmersionDescent
import LeanGeometry.Geometry.Kahler.SubmersionRegular
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Set Function
open scoped ContDiff Manifold

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] {π : X → V(d)}
    (hπ : ContMDiff I(n) I(d) ω π)
    (hsub : ∀ x, Surjective (mfderiv I(n) I(d) π x))
    (hf : ∀ y, IsCompact (π ⁻¹' {y}) ∧ IsConnected (π ⁻¹' {y}))

include hπ hsub hf in
theorem affine_descent_review (U : Set V(d)) (hU : IsOpen U) (h : X → ℂ)
    (hh : MDifferentiableOn I(n) 𝓘(ℂ) h (π ⁻¹' U))
    (Φ : Flow ℝ X) (hΦ : ∀ t, MDifferentiable I(n) I(n) (Φ t)) :
    (∃ H : V(d) → ℂ, ContDiffOn ℂ ω H U ∧
      (∀ x, π x ∈ U → h x = H (π x)) ∧
      ∀ W ⊆ U, IsOpen W → ∀ G : V(d) → ℂ,
        (∀ x, π x ∈ W → h x = G (π x)) → EqOn G H W) ∧
    regularValues n d π id = univ ∧
    (∃! Ψ : Flow ℝ V(d),
      (∀ t x, π (Φ t x) = Ψ t (π x)) ∧
      Continuous (uncurry Ψ.toFun) ∧ Ψ 0 = id ∧
      (∀ s t, Ψ (s+t) = Ψ s ∘ Ψ t) ∧
      (∀ t, ContDiff ℂ ω (Ψ t) ∧ LeftInverse (Ψ (-t)) (Ψ t) ∧
        RightInverse (Ψ (-t)) (Ψ t)) ∧
      (∀ t y, Φ t '' (π ⁻¹' {y}) = π ⁻¹' {Ψ t y}) ∧
      IsInvariant Ψ (regularValues n d π id)) := by
  have ho : Surjective π := fun y => preimage_singleton_nonempty.mp (hf y).2.nonempty
  refine ⟨?_, regularValues_id_eq_univ hπ hsub, ?_⟩
  · have hd (e : Chart n X) z (hz : z ∈ e.val.target) (hp : π (e.val.symm z) ∈ U) :
        DifferentiableAt ℂ (h ∘ e.val.symm) z :=
      mdifferentiableAt_iff_differentiableAt.mp
        ((hh.mdifferentiableAt ((hU.preimage hπ.continuous).mem_nhds hp)).comp z
          (mdifferentiableAt_atlas_symm e.property hz))
    obtain ⟨H, hH, he, _⟩ :=
      exists_contMDiffOn_factor_of_holomorphic_submersion hπ hsub hU (fun y _ => hf y) hd
    refine ⟨H, hH.contDiffOn, fun x hx => he hx, ?_⟩
    intro W hWU hW G hG
    obtain ⟨K, _, _, hu⟩ := exists_contMDiffOn_factor_of_holomorphic_submersion
      hπ hsub hW (fun y _ => hf y) (h := h) (fun e z hz hp => hd e z hz (hWU hp))
    exact (hu G (fun x hx => hG x hx)).trans (hu H (fun _ hx => he (hWU hx))).symm
  have hd (t : ℝ) (e q : Chart n X) z (hz : z ∈ e.val.target)
      (hmem : Φ t (e.val.symm z) ∈ q.val.source) :
      DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((mdifferentiableAt_atlas (I := I(n)) q.property hmem).comp z
        ((hΦ t _).comp z (mdifferentiableAt_atlas_symm e.property hz)))
  obtain ⟨Ψ, ⟨he, hhol, hreg⟩, _⟩ :=
    existsUnique_descended_analytic_flow_of_submersion hπ hsub hf Φ hd
  refine ⟨Ψ, ⟨he, Ψ.cont', Ψ.map_zero, fun s t => funext (Ψ.map_add s t),
    ?_, ?_, hreg d⟩, ?_⟩
  · intro t
    refine ⟨contDiff_iff_contDiffAt.mpr ?_, ?_, ?_⟩
    · intro y
      obtain ⟨K, hk, heq⟩ := hhol t y
      exact hk.congr_of_eventuallyEq heq.symm
    · intro y
      rw [← Ψ.map_add, neg_add_cancel, Ψ.map_zero_apply]
    · intro y
      rw [← Ψ.map_add, add_neg_cancel, Ψ.map_zero_apply]
  · intro t y
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      change π z = y at hz
      change π (Φ t z) = Ψ t y
      rw [he, hz]
    · intro hx
      change π x = Ψ t y at hx
      refine ⟨Φ (-t) x, ?_, ?_⟩
      · change π (Φ (-t) x) = y
        rw [he, hx, ← Ψ.map_add, neg_add_cancel, Ψ.map_zero_apply]
      · rw [← Φ.map_add, add_neg_cancel, Φ.map_zero_apply]
  · intro P hP
    apply Flow.ext
    intro t y
    obtain ⟨x, rfl⟩ := ho y
    exact (hP.1 t x).symm.trans (he t x)

assert_no_sorry affine_descent_review
#print axioms affine_descent_review
#print axioms LeanGeometry.Kahler.exists_contMDiffOn_factor_of_holomorphic_submersion
#print axioms LeanGeometry.Kahler.hasAnalyticDescent_of_holomorphic_submersion
#print axioms LeanGeometry.Kahler.existsUnique_descended_analytic_flow_of_submersion
