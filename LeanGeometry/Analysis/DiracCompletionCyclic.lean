module

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import LeanGeometry.Analysis.DiracCompletion
import LeanGeometry.Analysis.CyclicFredholmMultipliers

/-!
# Cyclic obstruction on the original domain of a Dirac operator

Lift an action and two families of multipliers from the original domain to
the graph completion. Their algebraic identities persist by density. The
bounded zeroth-order commutators on the original domain become compact
commutators on the completion, so the cyclic index obstruction applies.
-/

public section
namespace LeanGeometry.DiracCompletion

open UniformSpace

private theorem ext_dense {S W H : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {j : S → W} (hd : DenseRange j) {f g : W →L[ℂ] H}
    (h : ∀ x, f (j x) = g (j x)) : f = g :=
  DFunLike.coe_injective (hd.equalizer f.continuous g.continuous (funext h))

section Transport

variable {S W : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {k p : ℕ} {j : S →ₗ[ℂ] W}

private theorem commute_lift {A B : S →L[ℂ] S} {F G : W →L[ℂ] W}
    (hd : DenseRange j) (hF : ∀ x, F (j x) = j (A x)) (hG : ∀ x, G (j x) = j (B x))
    (h : Commute A B) : Commute F G := by
  show F * G = G * F
  apply ext_dense hd
  intro x
  change F (G (j x)) = G (F (j x))
  rw [hG, hF, hF, hG]
  exact congrArg j (DFunLike.congr_fun h.eq x)

private theorem sum_comp_lift {A B : Fin k → S →L[ℂ] S} {F G : Fin k → W →L[ℂ] W}
    (hd : DenseRange j) (hF : ∀ i x, F i (j x) = j (A i x))
    (hG : ∀ i x, G i (j x) = j (B i x))
    (h : ∑ i, (A i).comp (B i) = 1) :
    ∑ i, (F i).comp (G i) = 1 := by
  apply ext_dense hd
  intro x
  have hx := DFunLike.congr_fun h x
  simp only [sum_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self] at hx
  simp only [sum_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self,
    hG, hF, ← map_sum, hx]

private theorem weight_lift {z : ℂ} {A B : S →L[ℂ] S} {F G : W →L[ℂ] W}
    (hd : DenseRange j) (hF : ∀ x, F (j x) = j (A x)) (hG : ∀ x, G (j x) = j (B x))
    (h : A.comp B = z • B.comp A) :
    F.comp G = z • G.comp F := by
  apply ext_dense hd
  intro x
  have hx : A (B x) = z • B (A x) := DFunLike.congr_fun h x
  change F (G (j x)) = z • G (F (j x))
  rw [hG, hF, hF, hG, hx, map_smul]

private theorem pow_lift {A : S →L[ℂ] S} {F : W →L[ℂ] W}
    (hd : DenseRange j) (hF : ∀ x, F (j x) = j (A x)) (h : A ^ p = 1) :
    F ^ p = 1 := by
  have hpow (n : ℕ) (x : S) : (F ^ n) (j x) = j ((A ^ n) x) := by
    induction n with
    | zero => rw [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self]
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change F ((F ^ n) (j x)) = j (A ((A ^ n) x))
      rw [ih, hF]
  apply ext_dense hd
  intro x
  rw [hpow, h, one_apply_eq_self, one_apply_eq_self]

private theorem lift_identities {χ : ℂˣ} {A B : Fin k → S →L[ℂ] S}
    {U : S →L[ℂ] S} {L : W →L[ℂ] W} {F G : Fin k → W →L[ℂ] W}
    (hd : DenseRange j) (hL : ∀ x, L (j x) = j (U x))
    (hF : ∀ i x, F i (j x) = j (A i x)) (hG : ∀ i x, G i (j x) = j (B i x))
    (hAA : ∀ i j, Commute (A i) (A j)) (hBB : ∀ i j, Commute (B i) (B j))
    (hAB : ∀ i j, Commute (A i) (B j)) (hsum : ∑ i, (A i).comp (B i) = 1)
    (hA : ∀ i, U.comp (A i) = (χ : ℂ) • (A i).comp U)
    (hB : ∀ i, U.comp (B i) = (↑(χ⁻¹) : ℂ) • (B i).comp U) :
    (∀ i j, Commute (F i) (F j)) ∧ (∀ i j, Commute (G i) (G j)) ∧
    (∀ i j, Commute (F i) (G j)) ∧ (∑ i, (F i).comp (G i) = 1) ∧
    (∀ i, L.comp (F i) = (χ : ℂ) • (F i).comp L) ∧
    (∀ i, L.comp (G i) = (↑(χ⁻¹) : ℂ) • (G i).comp L) :=
  ⟨fun i j ↦ commute_lift hd (hF i) (hF j) (hAA i j),
    fun i j ↦ commute_lift hd (hG i) (hG j) (hBB i j),
    fun i j ↦ commute_lift hd (hF i) (hG j) (hAB i j),
    sum_comp_lift hd hF hG hsum,
    fun i ↦ weight_lift hd hL (hF i) (hA i),
    fun i ↦ weight_lift hd hL (hG i) (hB i)⟩

end Transport

variable {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup T] [NormedSpace ℂ T] {p k : ℕ} {χ : ℂˣ}

/-- On an incomplete domain the Rellich and coercivity estimates, dense range, and
a fixed nonzero constant in the kernel exclude a normalized commuting family
of opposite nontrivial weights with bounded commutators. -/
theorem false_of_cyclic_multipliers (hp : 0 < p) (hχ : χ ≠ 1)
    (D : S →ₗ[ℂ] T) (U : S →L[ℂ] S) (V : T →L[ℂ] T) (e : S)
    (hd : DenseRange D) (hrel : TotallyBounded {x : S | ‖x‖ ≤ 1 ∧ ‖D x‖ ≤ 1})
    (hcoer : ∃ C : ℝ, ∀ x, ∃ z : ℂ, ‖x - z • e‖ ≤ C * ‖D x‖)
    (hU : U ^ p = 1) (hDU : ∀ x, D (U x) = V (D x))
    (he : e ≠ 0) (hDe : D e = 0) (hUe : U e = e)
    (A B : Fin k → S →L[ℂ] S) (A' B' : Fin k → T →L[ℂ] T)
    (hAA : ∀ i j, Commute (A i) (A j)) (hBB : ∀ i j, Commute (B i) (B j))
    (hAB : ∀ i j, Commute (A i) (B j)) (hsum : ∑ i, (A i).comp (B i) = 1)
    (hAA' : ∀ i j, Commute (A' i) (A' j)) (hBB' : ∀ i j, Commute (B' i) (B' j))
    (hAB' : ∀ i j, Commute (A' i) (B' j)) (hsum' : ∑ i, (A' i).comp (B' i) = 1)
    (hA : ∀ i, U.comp (A i) = (χ : ℂ) • (A i).comp U)
    (hB : ∀ i, U.comp (B i) = (↑(χ⁻¹) : ℂ) • (B i).comp U)
    (hA' : ∀ i, V.comp (A' i) = (χ : ℂ) • (A' i).comp V)
    (hB' : ∀ i, V.comp (B' i) = (↑(χ⁻¹) : ℂ) • (B' i).comp V)
    (hKA : ∀ i, ∃ C : ℝ, ∀ x, ‖D (A i x) - A' i (D x)‖ ≤ C * ‖x‖)
    (hKB : ∀ i, ∃ C : ℝ, ∀ x, ‖D (B i x) - B' i (D x)‖ ≤ C * ‖x‖) : False := by
  obtain ⟨L, hL, _⟩ := exists_lift D hrel U V
    ⟨0, fun x ↦ by rw [hDU, sub_self, norm_zero, zero_mul]⟩
  choose F hF hKF using fun i ↦ exists_lift D hrel (A i) (A' i) (hKA i)
  choose G hG hKG using fun i ↦ exists_lift D hrel (B i) (B' i) (hKB i)
  have hj := denseRange_graphMap D
  let j := (Completion.toComplL : T →L[ℂ] Completion T).toLinearMap
  have hj' : DenseRange j := Completion.denseRange_coe
  have hF' (i : Fin k) (x : T) : (A' i).completion (j x) = j (A' i x) :=
    (A' i).completion_apply_coe x
  have hG' (i : Fin k) (x : T) : (B' i).completion (j x) = j (B' i x) :=
    (B' i).completion_apply_coe x
  have hV (x : T) : V.completion (j x) = j (V x) := V.completion_apply_coe x
  have hker := ker_operator D hDe hcoer
  have hdim : Module.finrank ℂ (operator D).ker = 1 := by
    rw [hker]
    apply finrank_span_singleton
    have hne : 0 < ‖graphMap D e‖ := by
      rw [norm_graphMap]
      exact (norm_pos_iff.mpr he).trans_le (le_max_left _ _)
    exact (norm_pos_iff (a := graphMap D e)).mp hne
  have hfix (x : Completion D.graph) (hx : operator D x = 0) : L x = x := by
    have hx' : x ∈ (operator D).ker := hx
    rw [hker, Submodule.mem_span_singleton] at hx'
    obtain ⟨z, rfl⟩ := hx'
    rw [map_smul, hL, hUe]
  have hDL : (operator D).comp L = V.completion.comp (operator D) := by
    refine ext_dense (W := Completion D.graph) (H := Completion T) hj ?_
    intro x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hL, operator_graphMap,
      operator_graphMap, V.completion_apply_coe, hDU]
  obtain ⟨hFF, hGG, hFG, hsumFG, hLF, hLG⟩ :=
    lift_identities (W := Completion D.graph) hj hL hF hG hAA hBB hAB hsum hA hB
  obtain ⟨hFF', hGG', hFG', hsumFG', hVF, hVG⟩ :=
    lift_identities (W := Completion T) hj' hV hF' hG' hAA' hBB' hAB' hsum' hA' hB'
  apply CyclicFredholm.false_of_cyclic_multipliers
    (W := Completion D.graph) (H := Completion T) hp hχ (operator D) L V.completion
    (A := F) (B := G) (A' := fun i ↦ (A' i).completion) (B' := fun i ↦ (B' i).completion)
  · exact surjective_operator D hd hrel
  · exact pow_lift (W := Completion D.graph) hj hL hU
  all_goals assumption

end LeanGeometry.DiracCompletion
