module

import LeanGeometry.Analysis.PDE.MovingRestriction
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.holderGraph
open Filter
open scoped Topology

variable {P Q V W ι : Type*} [TopologicalSpace ι]
  {a b : Q → P} {d w : Q → ℝ} {c e : W → V} {r : W → ℝ}
local notation "E" => (holderGraph c e r)
local notation "G" => (holderGraph a b d)
local notation "H" => (holderGraph a b w)

assert_no_sorry LeanGeometry.holderGraph.exists_continuous_restriction

example (hw : ∀ q, d q = w q ^ 2)
    (φ : ι → P → V) (ψ : ι → Q → W)
    (ha : ∀ i q, c (ψ i q) = φ i (a q)) (hb : ∀ i q, e (ψ i q) = φ i (b q))
    (hr : ∀ i q, r (ψ i q) = d q)
    (δ : ι → ι → ℝ) (hn : ∀ i j, 0 ≤ δ i j)
    (ht : ∀ i, Tendsto (δ i) (𝓝 i) (𝓝 0))
    (hd : ∀ i j (u : ↥E) p, ‖u.val.1 (φ j p) - u.val.1 (φ i p)‖ ≤ δ i j * ‖u‖) :
    ∃ T : ι → ↥E →L[ℝ] ↥H, Continuous T ∧
      ∀ i u p, (T i u).val.1 p = u.val.1 (φ i p) :=
  exists_continuous_restriction hw φ ψ ha hb hr δ hn ht hd

-- Fixed data also depend continuously on the moving index.
example (hw : ∀ q, d q = w q ^ 2)
    (φ : ι → P → V) (ψ : ι → Q → W)
    (ha : ∀ i q, c (ψ i q) = φ i (a q)) (hb : ∀ i q, e (ψ i q) = φ i (b q))
    (hr : ∀ i q, r (ψ i q) = d q)
    (δ : ι → ι → ℝ) (hn : ∀ i j, 0 ≤ δ i j)
    (ht : ∀ i, Tendsto (δ i) (𝓝 i) (𝓝 0))
    (hd : ∀ i j (u : ↥E) p, ‖u.val.1 (φ j p) - u.val.1 (φ i p)‖ ≤ δ i j * ‖u‖)
    (u : ↥E) : ∃ f : ι → ↥H, Continuous f ∧ ∀ i p, (f i).val.1 p = u.val.1 (φ i p) := by
  obtain ⟨T,hT,hv⟩ := exists_continuous_restriction hw φ ψ ha hb hr δ hn ht hd
  exact ⟨fun i ↦ T i u,hT.clm_apply continuous_const,fun i ↦ hv i u⟩

end LeanGeometry.holderGraph
