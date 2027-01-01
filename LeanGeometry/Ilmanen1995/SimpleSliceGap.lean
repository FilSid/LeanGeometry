module

public import LeanGeometry.Ilmanen1995.SimpleProjectedWinding
public import LeanGeometry.Ilmanen1995.AtlasNormalVariation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # An open length gap for single-turn spherical slices

An injective projection provides the initial single turn. Thereafter
the length cannot cross three halves of a circumference, since at the
crossing the curvature already controls the whole tilt.
-/

namespace LeanGeometry.Ilmanen1995

open Function Metric Set Filter
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "J" => Ioc (0 : ℝ) (2 * Real.pi)
local notation "basis" => Module.Basis.finTwoProd ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A single hit per ray gives injectivity even for the ambient position. -/
public theorem HasSliceWinding.injOn_of_one {X : Type*} {F : X → E} {U : Set X}
    {q : E} {Z : E →L[ℝ] ℂ} {s T δ : ℝ} {γ : ℝ → X} {k : ℤ}
    (h : HasSliceWinding F U q Z s T δ γ k) (hk : k.natAbs = 1) :
    InjOn F U := by
  intro x hx y hy hxy
  let α := Complex.arg (Z (F x - q))
  have hc := h.count α
  rw [hk] at hc
  obtain ⟨z,hz⟩ := ncard_eq_one.mp hc
  have hxz : x = z := hz.le ⟨hx, Complex.norm_mul_exp_arg_mul_I _⟩
  have hyz : y = z := hz.le ⟨hy,by rw [← hxy]; exact Complex.norm_mul_exp_arg_mul_I _⟩
  exact hxz.trans hyz.symm

namespace EmbeddedShrinkerChartAtlas

variable [FiniteDimensional ℝ E] (A : EmbeddedShrinkerChartAtlas E)
    {V : Set A.manifold} {γ : ℝ → A.manifold} {q : E} {s : ℝ}

/-- If the traversal is already projected injectively with small tilt,
or its length is at most `3πs`, it has a single turn, is injective in
space and has length *strictly* less than `3πs`. -/
public theorem short_slice_gap
    (hγ : ContMDiff IR IP ∞ γ) (hp : Periodic γ (2 * Real.pi))
    (hi : ∀ t, Injective (mfderiv IR IP γ t)) (hb : BijOn γ J V)
    (hs : 0 < s) (hr : ∀ t, ‖A.immersion (γ t) - q‖ = s)
    (hn : ∀ t, A.annularNormalHeight q (γ t) ≤ 1/16 * s)
    (hcurv : ∀ t, let i := A.chosenIdx (γ t)
      Real.sqrt (chartSecondFundamentalSq (A.G i) basis (A.sheetChart i (γ t))) * s ≤
        1/1000000)
    (hstart :
      (∃ (P : Submodule ℝ E), Nonempty (P ≃ₗᵢ[ℝ] ℂ) ∧ InjOn (P.starProjection ∘ A.immersion) V ∧
        ∀ t, ‖Pᗮ.starProjection -
          (TauCeti.normalSubspace IP A.immersion (γ t)).starProjection‖ ≤ 1/16) ∨
      (∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (A.immersion ∘ γ) t‖) ≤ 3 * Real.pi * s) :
    InjOn A.immersion V ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (A.immersion ∘ γ) t‖) < 3 * Real.pi * s ∧
    ∃ (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ) (k : ℤ), k.natAbs = 1 ∧
      HasSliceWinding A.immersion V q (sliceProjection e) s (2 * Real.pi)
        (2 * (((1:ℝ)/16 + 1/16)^2 + (1/16)^2)) γ k := by
  let L := ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (A.immersion ∘ γ) t‖
  have hP : ∃ P : Submodule ℝ E, Nonempty (P ≃ₗᵢ[ℝ] ℂ) ∧
      (InjOn (P.starProjection ∘ A.immersion) V ∨ L ≤ 3 * Real.pi * s) ∧
      ∀ t, ‖Pᗮ.starProjection -
        (TauCeti.normalSubspace IP A.immersion (γ t)).starProjection‖ ≤ 1/16 := by
    rcases hstart with ⟨P,he,hj,ht⟩ | hl
    · exact ⟨P,he,Or.inl hj,ht⟩
    obtain ⟨P,hP,he⟩ := A.exists_sliceProjection (γ 0)
    refine ⟨P,he,Or.inr hl,fun t ↦ ?_⟩
    obtain ⟨u,hu,heq⟩ := hp.exists_mem_Ioc Real.two_pi_pos t 0
    rw [zero_add] at hu
    rw [heq,congrArg (fun K : Submodule ℝ E ↦ K.starProjection) hP,norm_sub_rev]
    have hv := ((contMDiff_iff_contDiff.mp
      (A.contMDiff_immersion.comp hγ)).continuous_deriv (by simp)).norm
    refine (A.normalProjection_sub_le_length (C := (1/1000000)/s) hγ hu.1.le
      (fun t _ ↦ (le_div_iff₀ hs).mpr (hcurv t))).trans ?_
    refine (mul_le_mul_of_nonneg_left
      ((intervalIntegral.integral_mono_interval le_rfl hu.1.le hu.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (hv.intervalIntegrable _ _)).trans hl)
      (by positivity : 0 ≤ 8 * ((1/1000000)/s))).trans ?_
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hs]
    linarith only [mul_lt_mul_of_pos_right Real.pi_lt_four hs,hs]
  obtain ⟨P,⟨e⟩,hj,ht⟩ := hP
  obtain ⟨k,hk⟩ := exists_hasSliceWinding_of_normal_height e A.contMDiff_immersion
    A.injective_mfderiv_immersion hγ hp Real.two_pi_pos hi hb hs hr (by norm_num :
      ((1:ℝ)/16 + 1/16)^2 + (1/16)^2 ≤ 1/2) hn ht
  have hps := mul_pos Real.pi_pos hs
  have hk1 : k.natAbs = 1 := by
    rcases hj with hj | hl
    · let z (t : ℝ) := sliceProjection e (A.immersion (γ t) - q)
      obtain ⟨θ,hθ,hm⟩ := hk.argument
      have hz : Continuous z := (sliceProjection e).continuous.comp
        ((A.continuous_immersion.comp hγ.continuous).sub continuous_const)
      refine hθ.natAbs_eq_one_of_injOn Real.two_pi_pos (fun t ↦ by dsimp only; rw [hp]) hz hm ?_
      intro t ht u hu heq
      apply hb.injOn ht hu
      apply hj (hb.mapsTo ht) (hb.mapsTo hu)
      have eq' := e.injective heq
      change P.orthogonalProjectionOnto (A.immersion (γ t) - q) =
        P.orthogonalProjectionOnto (A.immersion (γ u) - q) at eq'
      rw [map_sub,map_sub,sub_left_inj] at eq'
      exact congrArg Subtype.val eq'
    · by_contra! hne
      have hpos := hk.positive
      have h2 : (2:ℝ) ≤ k.natAbs := by exact_mod_cast (show 2 ≤ k.natAbs by omega)
      unfold L at hl
      linarith only [hps, (abs_le.mp hk.length).1,hl,mul_le_mul_of_nonneg_right h2 hps.le]
  refine ⟨hk.injOn_of_one hk1,?_,P,e,k,hk1,hk⟩
  have hu := (abs_le.mp hk.length).2
  rw [hk1,Nat.cast_one] at hu
  linarith only [hu,hps]

end EmbeddedShrinkerChartAtlas
end LeanGeometry.Ilmanen1995
