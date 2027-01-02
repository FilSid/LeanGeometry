module

import LeanGeometry.Ilmanen1995.MaterialImmersionTower
import Mathlib.Util.AssertNoSorry

/-! # Smooth inclusions and the metric induced on the material interiors -/

namespace LeanGeometryTests.IlmanenMaterialImmersionTower

open LeanGeometry.Ilmanen1995 Function Set TopologicalSpace Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M X E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [TopologicalSpace X] [ChartedSpace Plane X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : X → E} {U : ℕ → Opens M} {V : ℕ → Opens X}

example (hf : ContMDiff IP 𝓘(ℝ, E) ∞ f) (e : ∀ n, Diffeomorph IP IP (U n) (V n) ∞)
    (hV : Monotone V) (hImm : ∀ n, ∀ x ∈ V n, Injective (mfderiv IP 𝓘(ℝ, E) f x)) :
    let ι := fun n (p : U n) ↦ f (e n p).val
    ∃ i : ∀ n m, n ≤ m → U n → U m,
      (∀ n m h, IsOpenEmbedding (i n m h) ∧ ContMDiff IP IP ∞ (i n m h)) ∧
      (∀ n m h p, (e m (i n m h p)).val = (e n p).val) ∧
      (∀ n, i n n le_rfl = id) ∧
      (∀ n m k h h', i m k h' ∘ i n m h = i n k (le_trans h h')) ∧
      (∀ n, ContMDiff IP 𝓘(ℝ, E) ∞ (ι n) ∧ ∀ p, Injective (mfderiv IP 𝓘(ℝ, E) (ι n) p)) ∧
      (∀ n m h, ι m ∘ i n m h = ι n) ∧
      (∀ n m h (p : U n) (v w : TangentSpace IP p),
        let d := mfderiv IP IP (i n m h) p
        let D := mfderiv IP 𝓘(ℝ, E) (ι m) (i n m h p)
        let D' := mfderiv IP 𝓘(ℝ, E) (ι n) p
        inner (E := E) ℝ (D (d v)) (D (d w)) = inner (E := E) ℝ (D' v) (D' w)) ∧
      ∀ n m h (B : Set E), f ⁻¹' B ⊆ (V n : Set X) →
        BijOn (i n m h) (ι n ⁻¹' B) (ι m ⁻¹' B) :=
  exists_material_immersion_tower hf e hV hImm

assert_no_sorry exists_material_immersion_tower

end LeanGeometryTests.IlmanenMaterialImmersionTower
