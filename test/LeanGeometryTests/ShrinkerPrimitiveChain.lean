module

import LeanGeometry.Bridges.Kahler.PrimitiveChain
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter Function Set Topology
open Real (exp exp_pos tendsto_exp_neg_atTop_nhds_zero)
open scoped ContDiff Manifold

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] {π : X → Y}
local notation "V" => (Fin n → ℂ)

example (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    {U : ℝ → X → ℝ} {G : X → ℝ} {a : ℝ} (ha : 0 < a)
    (hU : TendstoLocallyUniformly U (fun x ↦ G x / a) atTop) (hg : Continuous G)
    (hd : ∀ (s : ℝ) (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℝ 2 (U s ∘ e.val.symm) z ∧ ∀ u v,
        exp (-2 * a * s) * pullbackPairing w (Φ s) e z u v =
          exp (-2 * a * s) * w.val e z ![u,v] + localDDC (U s ∘ e.val.symm) z ![u,v])
    (hp : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ (v : V) (s : ℝ),
      0 ≤ exp (-2 * a * s) * pullbackPairing w (Φ s) e z v (Complex.I • v))
    (hπ : IsQuotientMap π)
    {I : Type*} (m : I → ℕ) (F : I → Type*) [∀ i, TopologicalSpace (F i)]
    [∀ i, ChartedSpace (Fin (m i) → ℂ) (F i)] [∀ i, CompactSpace (F i)]
    [∀ i, PreconnectedSpace (F i)] (u : ∀ i, F i → X) (hu : ∀ i, Continuous (u i))
    (hdu : ∀ i (a : Chart (m i) (F i)) (e : Chart n X) z, z ∈ a.val.target →
      u i (a.val.symm z) ∈ e.val.source → ContDiffAt ℂ 2 (e.val ∘ u i ∘ a.val.symm) z)
    (hchain : ∀ x y, π x = π y →
      Relation.ReflTransGen (fun a b ↦ ∃ i, a ∈ range (u i) ∧ b ∈ range (u i)) x y) :
    ∃! H : C(Y, ℝ), ∀ x, G x = H (π x) :=
  existsUnique_descended_potential_of_chain w Φ ha hU hg hd hp hπ m F u hu hdu hchain

assert_no_sorry LeanGeometry.Kahler.existsUnique_descended_potential_of_chain
