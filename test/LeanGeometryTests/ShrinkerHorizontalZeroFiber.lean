module

import LeanGeometry.Geometry.Kahler.HorizontalZeroFiber
import Mathlib.Util.AssertNoSorry

/-! # The holomorphic zero fiber and its restricted Kähler form -/

open KAWA Set Function IsManifold LeanGeometry.Kahler
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "ZeroFiber(" Z ")" => {x // Z x = 0}

variable {n k d r : ℕ} {X M : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  {Z : X → V(k)} {P : V(n) ≃L[ℂ] (V(k) × V(d))}

section Adapted
variable [ChartedSpace V(d) ZeroFiber(Z)]

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : OpenPartialHomeomorph X V(n)} {g : Chart d ZeroFiber(Z)}
    (h : IsFiberSlice Z 0 P a g.val) {F : E → ZeroFiber(Z)} {v : E}
    (hg : F v ∈ g.val.source) (hF : ContinuousAt F v)
    (ha : ContDiffAt ℂ ω (a ∘ Subtype.val ∘ F) v) :
    ContDiffAt ℂ ω (g.val ∘ F) v :=
  zero_fiber_chart_comp_contDiffAt h hg hF ha

variable [IsManifold I(d) ω ZeroFiber(Z)]
  (A : Chart d ZeroFiber(Z) → OpenPartialHomeomorph X V(n))
  (hA : ∀ e, IsFiberSlice Z 0 P (A e) e.val)

example : ContMDiff I(d) I(n) ω (Subtype.val : ZeroFiber(Z) → X) :=
  contMDiff_zero_fiber_inclusion A hA

example [TopologicalSpace M] [ChartedSpace V(r) M] [IsManifold I(r) ω M]
    {F : M → ZeroFiber(Z)} (hF : ContMDiff I(r) I(n) ω (Subtype.val ∘ F)) :
    ContMDiff I(r) I(d) ω F :=
  contMDiff_zero_fiber_lift A hA hF

end Adapted

example {G : X → ℝ} {a : ℝ} (hG : IsProperMap G) (ha : a ≠ 0)
    (hZ : ∀ x, 2 * G x = a * ∑ i, ‖Z x i‖ ^ 2) : CompactSpace ZeroFiber(Z) :=
  compactSpace_zero_fiber_of_proper_norm_sq hG ha hZ

example [IsManifold I(n) ω X] [T3Space X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a) (hZ : ContMDiff I(n) I(k) ω Z)
    (hsub : ∀ x, Surjective (mfderiv I(n) I(k) Z x)) (hzero : 0 ∈ range Z) :
    ∃ (c : ChartedSpace V(n - k) ZeroFiber(Z)) (P : V(n) ≃L[ℂ] (V(k) × V(n - k))),
      letI := c
      IsManifold I(n - k) ω ZeroFiber(Z) ∧
      ContMDiff I(n - k) I(n) ω (Subtype.val : ZeroFiber(Z) → X) ∧
      ∃ A : Chart (n - k) ZeroFiber(Z) → OpenPartialHomeomorph X V(n),
        (∀ e, IsFiberSlice Z 0 P (A e) e.val) ∧
        ∃ b : ↥(closedForms (n - k) ZeroFiber(Z)), IsPositiveForm b ∧
          ∀ (e : Chart (n - k) ZeroFiber(Z)) (g : Chart n X) (v : V(n - k)),
            v ∈ e.val.target → (e.val.symm v).val ∈ g.val.source →
            ∀ u t : V(n - k), b.val e v ![u,t] = w.val g (g.val (e.val.symm v).val)
              ![fderiv ℂ (fun q ↦ g.val (e.val.symm q).val) v u,
                fderiv ℂ (fun q ↦ g.val (e.val.symm q).val) v t] :=
  exists_shrinker_zero_fiber hs hZ hsub hzero

assert_no_sorry LeanGeometry.Kahler.contMDiff_zero_fiber_inclusion
assert_no_sorry LeanGeometry.Kahler.zero_fiber_chart_comp_contDiffAt
assert_no_sorry LeanGeometry.Kahler.contMDiff_zero_fiber_lift
assert_no_sorry LeanGeometry.Kahler.compactSpace_zero_fiber_of_proper_norm_sq
assert_no_sorry LeanGeometry.Kahler.exists_shrinker_zero_fiber
