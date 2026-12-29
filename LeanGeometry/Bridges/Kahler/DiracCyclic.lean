module

public import LeanGeometry.Bridges.Kahler.DiracMultiplierNorm
public import Mathlib.GroupTheory.OrderOfElement
import LeanGeometry.Analysis.DiracCompletionCyclic
import LeanGeometry.Bridges.Kahler.DiracPullbackNorm
import LeanGeometry.Geometry.Manifold.ShrinkerCoverCharacter
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The cyclic obstruction on compact weighted exterior sections

A nontrivial finite free cyclic action supplies normalized smooth multipliers
of opposite character. Their commutators with Dirac are bounded on sections.
Together with the analytic hypotheses for the even-to-odd Dirac operator,
these data contradict the equivariant index calculation on the graph completion.
-/

public section
namespace LeanGeometry.Kahler.PolySection

open KAWA
open scoped ContDiff Manifold ComplexConjugate

local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
local notation "FunC(" n "," X ")" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℂ), ℂ⟯

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X] {E : X ≃ₜ X}

private theorem real_smooth_action (hE : ContMDiff I(n) I(n) ω E) :
    ContMDiff 𝓘(ℝ, V(n)) 𝓘(ℝ, V(n)) ∞ E := by
  intro x
  have hx := hE x
  rw [contMDiffAt_iff, ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at hx ⊢
  exact ⟨hx.1, (hx.2.restrict_scalars ℝ).of_le le_top⟩

variable [IsManifold I(n) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯}

private theorem exists_cyclic_multipliers (hp : 1 < orderOf E)
    (hfree : ∀ i : ℕ, ¬ orderOf E ∣ i → ∀ y, (E ^ i) y ≠ y) (hE : ContMDiff I(n) I(n) ω E) :
    ∃ (χ : ℂˣ) (k : ℕ) (a b : Fin k → FunC(n, X)), χ ≠ 1 ∧
      (∀ i x, a i (E x) = (χ : ℂ) * a i x) ∧
      (∀ i x, b i (E x) = (↑(χ⁻¹) : ℂ) * b i x) ∧ ∀ x, ∑ i, a i x * b i x = 1 := by
  let : IsManifold 𝓘(ℝ, V(n)) ∞ X := real_smooth_manifold
  have hpos := zero_lt_one.trans hp
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (orderOf E : ℂ))
  have hζ : IsPrimitiveRoot ζ (orderOf E) := Complex.isPrimitiveRoot_exp _ hpos.ne'
  let χ := Units.mk0 ζ (hζ.ne_zero hpos.ne')
  have hn := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hpos.ne'
  obtain ⟨k, _, g, hg, he, hsum⟩ := exists_normalized_smooth_cyclic_character
    (real_smooth_action hE) hpos hfree hζ.pow_eq_one
  let a : Fin k → FunC(n, X) := fun i ↦ ⟨g i, hg i⟩
  let b : Fin k → FunC(n, X) := fun i ↦
    ⟨fun x ↦ conj (g i x), Complex.conjCLE.contDiff.contMDiff.comp (hg i)⟩
  refine ⟨χ, k, a, b, fun h ↦ hζ.ne_one hp (congrArg Units.val h), he, ?_, ?_⟩
  · intro i x
    rw [Units.val_inv_eq_inv_val]
    change conj (g i (E x)) = ζ⁻¹ * conj (g i x)
    rw [he, map_mul, Complex.inv_eq_conj hn]
  · intro x
    change ∑ i, g i x * conj (g i x) = 1
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum, hsum,
      Complex.ofReal_one]

omit [T2Space X] [CompactSpace X] in
private theorem pullback_weight (hE : ContMDiff I(n) I(n) ω E)
    (hEi : ContMDiff I(n) I(n) ω E.symm) {h : FunC(n, X)} {c : ℂ}
    (hc : ∀ x, h (E x) = c * h x) (u : PolySection hw f) :
    pullback hw f E hE hEi (multiplier hw f h u) =
      c • multiplier hw f h (pullback hw f E hE hEi u) := by
  let k : FunC(n, X) := ⟨h ∘ E, h.contMDiff.comp (real_smooth_action hE)⟩
  have hk (x : X) : k x = h (E x) := rfl
  rw [pullback_multiplier hE hEi hk]
  refine ext fun e z _ ↦ ?_
  rw [multiplier_coeff, hk, hc, coeff_smul, Pi.smul_apply, Pi.smul_apply,
    multiplier_coeff, mul_smul]

variable (hw f)

private theorem gradePullback_weight (b : ℕ)
    (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm)
    (hf : ∀ x, f (E x) = f x)
    (hi : ∀ (e q : Chart n X) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      let H := q.val ∘ E ∘ e.val.symm
      ContDiffAt ℂ ω H z ∧ ∀ a d, w.val e z ![a, d] =
        w.val q (H z) ![fderiv ℂ H z a, fderiv ℂ H z d])
    {h : FunC(n, X)} {c : ℂ} (hc : ∀ x, h (E x) = c * h x) :
    (gradePullback hw f b E hE hEi hf hi).comp (gradeMultiplier hw f b h) =
      c • (gradeMultiplier hw f b h).comp (gradePullback hw f b E hE hEi hf hi) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    gradePullback_apply, gradePullback_apply]
  exact Subtype.ext (pullback_weight hE hEi hc u.val)

/-- A free nontrivial finite cyclic action by holomorphic isometries preserving the
potential is incompatible with dense range, Rellich compactness and coercivity
modulo the vacuum for the weighted Dirac operator on even sections. -/
theorem false_of_free_action [Nonempty X] (hp : 1 < orderOf E)
    (hfree : ∀ i : ℕ, ¬ orderOf E ∣ i → ∀ y, (E ^ i) y ≠ y)
    (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm)
    (hf : ∀ x, f (E x) = f x)
    (hi : ∀ (e q : Chart n X) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      let H := q.val ∘ E ∘ e.val.symm
      ContDiffAt ℂ ω H z ∧ ∀ a d, w.val e z ![a, d] =
        w.val q (H z) ![fderiv ℂ H z a, fderiv ℂ H z d])
    (hd : DenseRange (gradeDirac hw f 0))
    (hrel : TotallyBounded {u : ↥(grade hw f 0) | ‖u‖ ≤ 1 ∧ ‖gradeDirac hw f 0 u‖ ≤ 1})
    (hcoer : ∃ C : ℝ, ∀ u, ∃ c : ℂ,
      ‖u - c • (⟨vacuum hw f, vacuum_mem_grade hw f⟩ : ↥(grade hw f 0))‖ ≤
        C * ‖gradeDirac hw f 0 u‖) : False := by
  obtain ⟨χ, k, a, b, hχ, ha, hb, hsum⟩ := exists_cyclic_multipliers hp hfree hE
  let e : ↥(grade hw f 0) := ⟨vacuum hw f, vacuum_mem_grade hw f⟩
  have he : e ≠ 0 := fun h ↦ vacuum_ne_zero hw f (congrArg Subtype.val h)
  have hd₀ : gradeDirac hw f 0 e = 0 := Subtype.ext (dirac_vacuum hw f)
  have he₀ : gradePullback hw f 0 E hE hEi hf hi e = e := by
    rw [gradePullback_apply]
    exact Subtype.ext (pullback_vacuum hw f hE hEi)
  have hDU (u : ↥(grade hw f 0)) :
      gradeDirac hw f 0 (gradePullback hw f 0 E hE hEi hf hi u) =
        gradePullback hw f 1 E hE hEi hf hi (gradeDirac hw f 0 u) := by
    rw [gradePullback_apply, gradePullback_apply]
    exact (pullbackGrade_gradeDirac 0 hE hEi hf hi u).symm
  exact DiracCompletion.false_of_cyclic_multipliers (zero_lt_one.trans hp) hχ
    (gradeDirac hw f 0) (gradePullback hw f 0 E hE hEi hf hi)
    (gradePullback hw f 1 E hE hEi hf hi) e hd hrel hcoer
    (gradePullback_pow_eq_one hw f 0 hE hEi hf hi (pow_orderOf_eq_one E)) hDU he hd₀ he₀
    (fun i ↦ gradeMultiplier hw f 0 (a i)) (fun i ↦ gradeMultiplier hw f 0 (b i))
    (fun i ↦ gradeMultiplier hw f 1 (a i)) (fun i ↦ gradeMultiplier hw f 1 (b i))
    (fun _ _ ↦ gradeMultiplier_comm hw f 0 _ _) (fun _ _ ↦ gradeMultiplier_comm hw f 0 _ _)
    (fun _ _ ↦ gradeMultiplier_comm hw f 0 _ _) (sum_gradeMultiplier_comp hw f 0 a b hsum)
    (fun _ _ ↦ gradeMultiplier_comm hw f 1 _ _) (fun _ _ ↦ gradeMultiplier_comm hw f 1 _ _)
    (fun _ _ ↦ gradeMultiplier_comm hw f 1 _ _) (sum_gradeMultiplier_comp hw f 1 a b hsum)
    (fun i ↦ gradePullback_weight hw f 0 hE hEi hf hi (ha i))
    (fun i ↦ gradePullback_weight hw f 0 hE hEi hf hi (hb i))
    (fun i ↦ gradePullback_weight hw f 1 hE hEi hf hi (ha i))
    (fun i ↦ gradePullback_weight hw f 1 hE hEi hf hi (hb i))
    (fun i ↦ exists_bound_gradeDirac_multiplier_sub hw f 0 (a i))
    (fun i ↦ exists_bound_gradeDirac_multiplier_sub hw f 0 (b i))

end LeanGeometry.Kahler.PolySection
end
