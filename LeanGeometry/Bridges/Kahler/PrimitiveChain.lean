module

public import LeanGeometry.Geometry.Kahler.FlowPairing
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Logic.Relation
import LeanGeometry.Bridges.Kahler.PrimitiveCompactImage
import Mathlib.Tactic.Linarith

/-! # Descent of the homogeneous limit along compact chains

The argument on a compact holomorphic image applies on each link of
a finite chain. This also treats singular fibers provided they have
such chains, allowing the dimension to vary from link to link.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Function Set Topology
open Real (exp exp_pos tendsto_exp_neg_atTop_nhds_zero)
open scoped ContDiff Manifold

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] {π : X → Y}
local notation "V" => (Fin n → ℂ)

/-- The homogeneous limit descends uniquely to the base of the same
flow quotient. No smoothness of the fibers themselves is required. -/
theorem existsUnique_descended_potential_of_chain (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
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
    ∃! H : C(Y, ℝ), ∀ x, G x = H (π x) := by
  have hexp : Tendsto (fun t : ℝ ↦ exp (-2 * a * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop (mul_pos zero_lt_two ha) tendsto_id)
  have hb (t : ℝ) (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
      ContDiffAt ℝ 2 (U t ∘ e.val.symm) z ∧ ∀ v : V,
        -(exp (-2 * a * t) * w.val e z ![v,Complex.I • v]) ≤
          localDDC (U t ∘ e.val.symm) z ![v,Complex.I • v] := by
    refine ⟨(hd t e z hz).1, fun v ↦ ?_⟩
    have h := hp e z hz v t
    rw [(hd t e z hz).2] at h
    linarith
  have hlink (i : I) (v w' : F i) : G (u i v) = G (u i w') := by
    have h := eq_of_compact_holomorphic_image w hU (hg.div_const a) hexp
      (fun _ ↦ (exp_pos _).le) hb (u i) (hu i) (hdu i) v w'
    exact (div_left_inj₀ ha.ne').mp h
  have hfac : FactorsThrough G π := by
    intro x y hxy
    have h := hchain x y hxy
    clear hxy
    induction h with
    | refl => rfl
    | tail _ h ih =>
      rcases h with ⟨i, ⟨v, rfl⟩, ⟨w', rfl⟩⟩
      exact ih.trans (hlink i v w')
  obtain ⟨s, hs⟩ := hπ.surjective.hasRightInverse
  have he (x : X) : G x = G (s (π x)) := hfac (hs _).symm
  have hc : Continuous (G ∘ s) := by
    rw [hπ.continuous_iff]
    rwa [show (G ∘ s) ∘ π = G from funext fun x ↦ (he x).symm]
  refine ⟨⟨G ∘ s, hc⟩, he, fun H hH ↦ ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := hπ.surjective y
  exact (hH x).symm.trans (he x)

end LeanGeometry.Kahler
