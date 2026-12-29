module

public import LeanGeometry.Geometry.Kahler.RealProduct
public import Mathlib.Topology.Homeomorph.Quotient
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# The real product as a finite quotient

The bottom subgroup acts on the product by homeomorphisms. Its action is
proved to preserve the product metric in real coordinates. The orbit space
uses Mathlib’s quotient topology, and its inverse projection supplies the
quotient coordinates in which the metric identity is transported.
-/

public section

open KAWA LeanGeometry.Kahler Filter
open scoped Manifold ContDiff RealInnerProductSpace Topology
local notation "V(" n ")" => (Fin n → ℂ)
local notation "R(" n ")" => EuclideanSpace ℝ (Fin (2 * n))

namespace LeanGeometry.Kahler

variable {n m k : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
  [ChartedSpace V(n) X] [ChartedSpace V(m) N]
  {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}

/-- The trivial subgroup acting on the product by evaluation. -/
abbrev TrivialProductGroup (N : Type*) [TopologicalSpace N] (k : ℕ) :=
  (⊥ : Subgroup (Homeomorph (N × R(k)) (N × R(k))))

/-- The orbit quotient of the product by the trivial subgroup. -/
abbrev TrivialProductQuotient (N : Type*) [TopologicalSpace N] (k : ℕ) :=
  MulAction.orbitRel.Quotient (TrivialProductGroup N k) (N × R(k))

/-- The inverse to the orbit projection, with the quotient topology. -/
@[expose] def trivialProductQuotientHomeomorph : TrivialProductQuotient N k ≃ₜ N × R(k) :=
  Homeomorph.quotientTrivial _ (by
    intro x y h
    rcases h with ⟨g, hg⟩
    have hg1 : g = 1 := Subsingleton.elim _ _
    simpa [hg1] using hg.symm)

/-- The forward map is the canonical orbit projection. -/
@[simp] theorem trivialProductQuotientHomeomorph_symm_apply (p : N × R(k)) :
    (trivialProductQuotientHomeomorph (N := N) (k := k)).symm p = Quotient.mk'' p := rfl

/-- A homeomorphism preserving the product metric in real product charts.
Every point and its image must share a chart of `N`, ensuring the metric
identity applies at every point. -/
@[expose] def IsProductMetricIsometry (b : ↥(closedForms m N)) (T : (N × R(k)) ≃ₜ (N × R(k))) : Prop :=
  (∀ a : N × R(k), ∃ e : Chart m N, a.1 ∈ e.val.source ∧
      (T a).1 ∈ e.val.source) ∧
  ∀ (e : Chart m N) (z : V(m)) (t : R(k)), z ∈ e.val.target →
    (T (e.val.symm z, t)).1 ∈ e.val.source →
    let q := fun a : V(m) × R(k) ↦ e.val (T (e.val.symm a.1, a.2)).1
    let p := fun a : V(m) × R(k) ↦ (T (e.val.symm a.1, a.2)).2
    ContDiffAt ℝ ∞ q (z,t) ∧ ContDiffAt ℝ ∞ p (z,t) ∧
      ∀ u v : V(m) × R(k),
        b.val e z ![u.1,Complex.I • v.1] + ⟪u.2,v.2⟫ =
        b.val e (q (z,t)) ![fderiv ℝ q (z,t) u,Complex.I • fderiv ℝ q (z,t) v] +
          ⟪fderiv ℝ p (z,t) u,fderiv ℝ p (z,t) v⟫


/-- Every element of the trivial group preserves the product metric. -/
theorem trivialGroup_isometry (γ : TrivialProductGroup N k) :
    IsProductMetricIsometry (k := k) b γ.val := by
  have hγ : γ = 1 := Subsingleton.elim _ _
  subst γ
  constructor
  · intro a
    exact ⟨achart V(m) a.1, mem_chart_source _ _, by simp [mem_chart_source]⟩
  intro e z t hz _
  have h : (fun a : V(m) × R(k) ↦ e.val (e.val.symm a.1)) =ᶠ[𝓝 (z,t)] Prod.fst := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (e.val.open_target.mem_nhds hz)] with a ha
    exact e.val.right_inv ha
  have hd := h.fderiv_eq (𝕜 := ℝ)
  simp only [Subgroup.coe_one, Homeomorph.one_apply]
  refine ⟨?_, ?_, ?_⟩
  · exact contDiff_fst.contDiffAt.congr_of_eventuallyEq h
  · exact contDiff_snd.contDiffAt
  · intro u v
    rw [hd]
    simp [e.val.right_inv hz, fderiv_fst, fderiv_snd]

/-- The quotient chart coordinates are pulled back by the inverse projection. -/
@[expose] def IsTrivialQuotientIsometry (w : ↥(closedForms n X)) (b : ↥(closedForms m N))
    (η : X ≃ₜ TrivialProductQuotient N k) : Prop :=
  IsRealProduct w b (η.trans trivialProductQuotientHomeomorph)

/-- A product isometry descends through the trivial finite group of isometries. -/
theorem IsRealProduct.trivial_quotient {ψ : X ≃ₜ N × R(k)} (h : IsRealProduct w b ψ) :
    ∃ η : X ≃ₜ TrivialProductQuotient N k,
      (∀ x, η x = Quotient.mk'' (ψ x)) ∧ IsTrivialQuotientIsometry w b η := by
  refine ⟨ψ.trans trivialProductQuotientHomeomorph.symm, ?_, ?_⟩
  · intro x
    rfl
  · change IsRealProduct w b ((ψ.trans trivialProductQuotientHomeomorph.symm).trans
      trivialProductQuotientHomeomorph)
    have heq : (ψ.trans trivialProductQuotientHomeomorph.symm).trans
        trivialProductQuotientHomeomorph = ψ := by
      apply Homeomorph.ext
      intro x
      exact trivialProductQuotientHomeomorph.apply_symm_apply (ψ x)
    rw [heq]
    exact h

/-- The acting group is finite. -/
theorem trivialProductGroup_finite : Finite (TrivialProductGroup N k) := inferInstance

/-- The action of each group element is the identity at every point. -/
theorem trivialProductGroup_smul (γ : TrivialProductGroup N k) (p : N × R(k)) :
    γ • p = p := by
  have hγ : γ = 1 := Subsingleton.elim _ _
  subst γ
  exact one_smul _ _

end LeanGeometry.Kahler
