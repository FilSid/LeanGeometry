module

import LeanGeometry.Geometry.Complex.HolomorphicCircleSlice
import LeanGeometry.Bridges.Kahler.ShrinkerCircleStabilizer
import Mathlib.Util.AssertNoSorry

open Filter Set IsManifold MulAction LeanGeometry LeanGeometry.Kahler KAWA
open scoped Manifold ContDiff Topology

section FiniteAction

variable {E X H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [TopologicalSpace X] [ChartedSpace E X]
  [Group H] [Finite H] [MulAction H X] {x : X}

local notation "I" => 𝓘(ℂ, E)

example [IsManifold I ω X]
    (hhol : ∀ h : H, ContMDiff I I ω fun y : X ↦ h • y) (hfix : ∀ h : H, h • x = x) :
    ∃ (σ : ContRepresentation ℂ H E) (e : OpenPartialHomeomorph X E),
      x ∈ e.source ∧ e x = 0 ∧ e ∈ maximalAtlas I ω X ∧
      (∀ h : H, ∀ y ∈ e.source, h • y ∈ e.source ∧ e (h • y) = σ h (e y)) ∧
      (∀ h : H, ∀ z ∈ e.target, σ h z ∈ e.target ∧ e.symm (σ h z) = h • e.symm z) ∧
      (∀ h : H, HasFDerivAt (e ∘ (h • ·) ∘ e.symm) (σ h) 0) ∧
      ∀ h : H, σ h = 1 ↔ h ∈ TauCeti.MulAction.germKernel H x :=
  exists_holomorphic_finite_action_chart hhol hfix

example [T2Space X] [PreconnectedSpace X] [FaithfulSMul H X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hhol : ∀ h : H, ContMDiff I I ω fun y : X ↦ h • y)
    {ρ : ContRepresentation ℂ H F}
    (hk : ∀ h : H, ρ h = 1 ↔ h ∈ TauCeti.MulAction.germKernel H x) :
    Function.Injective ρ :=
  injective_of_holomorphic_germKernel hhol hk

end FiniteAction

local notation "V(" m ")" => (Fin m → ℂ)

variable {n : ℕ}

example {H : Type*} [Group H] [Finite H] (σ : ContRepresentation ℂ H V(n)) {v : V(n)}
    (hv : v ≠ 0) (hf : ∀ h, σ h v = v) :
    ∃ (ρ : ContRepresentation ℂ H V(n - 1)) (T : V(n) ≃L[ℂ] ℂ × V(n - 1)),
      T v = (1, 0) ∧ (∀ h u, T (σ h u) = ((T u).1, ρ h (T u).2)) ∧
      ∀ h, ρ h = 1 ↔ σ h = 1 :=
  exists_equivariant_split_fixed_vector σ hv hf

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [MulAction Circle X] [ContinuousSMul Circle X] {x : X}

local notation "I" => 𝓘(ℂ, V(n))
local notation "J" => 𝓘(ℂ, ℂ × V(n - 1))

example [IsManifold I ω X] [Finite (stabilizer Circle x)]
    (hhol : ∀ g : Circle, ContMDiff I I ω fun y : X ↦ g • y)
    (a : OpenPartialHomeomorph X V(n)) (ha : a ∈ maximalAtlas I ω X) (hx : x ∈ a.source)
    {v : V(n)} (hvel : HasDerivAt (fun t ↦ a (Circle.exp t • x)) v 0) (hv : v ≠ 0) :
    ∃ (ρ : ContRepresentation ℂ (stabilizer Circle x) V(n - 1))
      (e : OpenPartialHomeomorph X (ℂ × V(n - 1))),
      x ∈ e.source ∧ e x = 0 ∧ ContMDiffOn I J ω e e.source ∧
      ContMDiffOn J I ω e.symm e.target ∧
      HasDerivAt (fun t ↦ e (Circle.exp t • x)) (1, 0) 0 ∧
      (∀ h : stabilizer Circle x, ∀ y ∈ e.source,
        h.val • y ∈ e.source ∧ e (h.val • y) = ((e y).1, ρ h (e y).2)) ∧
      (∀ h, ρ h = 1 ↔ h ∈ TauCeti.MulAction.germKernel (stabilizer Circle x) x) ∧
      let s := fun z ↦ e.symm (0, z)
      s 0 = x ∧ ContMDiffAt 𝓘(ℂ, V(n - 1)) I ω s 0 ∧
        ∀ᶠ z in 𝓝 0, ∀ h : stabilizer Circle x, s (ρ h z) = h.val • s z :=
  exists_holomorphic_circle_slice hhol a ha hx hvel hv

-- On a regular Hamiltonian level, both finiteness and the nonzero velocity
-- follow from regularity. The transverse representation is faithful.
example [IsManifold I ω X] [T2Space X] [PreconnectedSpace X] [FaithfulSMul Circle X]
    {w : ↥(closedForms n X)} (hw : IsPositiveForm w)
    (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯)
    (hgen : ∀ (y : X) (a : Chart n X), y ∈ a.val.source →
      HasDerivAt (fun t ↦ a.val (Circle.exp t • y)) (Complex.I • hw.chartGradient f a (a.val y)) 0)
    (hhol : ∀ g : Circle, ContMDiff I I ω fun y : X ↦ g • y)
    (t : ℝ) (hreg : TauCeti.IsRegularValue 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) f t) (hx : f x = t) :
    ∃ (ρ : ContRepresentation ℂ (stabilizer Circle x) V(n - 1))
      (e : OpenPartialHomeomorph X (ℂ × V(n - 1))),
      Function.Injective ρ ∧ x ∈ e.source ∧ e x = 0 ∧
      ContMDiffOn I J ω e e.source ∧ ContMDiffOn J I ω e.symm e.target ∧
      HasDerivAt (fun t ↦ e (Circle.exp t • x)) (1, 0) 0 ∧
      let s := fun z ↦ e.symm (0, z)
      s 0 = x ∧ ContMDiffAt 𝓘(ℂ, V(n - 1)) I ω s 0 ∧
        ∀ᶠ z in 𝓝 0, ∀ h : stabilizer Circle x, s (ρ h z) = h.val • s z := by
  have : Finite (stabilizer Circle x) := hw.finite_stabilizer_of_regular f hgen t hreg x hx
  let a := achart V(n) x
  have ha : x ∈ a.val.source := mem_chart_source _ _
  have hv := smul_ne_zero Complex.I_ne_zero (hw.chartGradient_ne_zero_of_regular f t hreg x hx a ha)
  obtain ⟨ρ, e, he, he0, hd, hi, ht, -, hk, hs⟩ :=
    exists_holomorphic_circle_slice hhol a.val (subset_maximalAtlas a.property) ha (hgen x a ha) hv
  have hh (h : stabilizer Circle x) : ContMDiff I I ω fun y : X ↦ h • y := hhol h.val
  exact ⟨ρ, e, injective_of_holomorphic_germKernel hh hk, he, he0, hd, hi, ht, hs⟩

assert_no_sorry LeanGeometry.exists_holomorphic_finite_action_chart
assert_no_sorry LeanGeometry.injective_of_holomorphic_germKernel
assert_no_sorry LeanGeometry.exists_equivariant_split_fixed_vector
assert_no_sorry LeanGeometry.exists_holomorphic_circle_slice
