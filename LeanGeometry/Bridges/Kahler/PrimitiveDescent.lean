module

public import LeanGeometry.Geometry.Kahler.FlowPairing
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import LeanGeometry.Bridges.Kahler.PrimitiveCompactImage
import Mathlib.Tactic.Linarith

/-! # Descent of the homogeneous potential over the regular locus

The quotient map may have a different compact connected complex
manifold over each base point. Only coverage of each fiber by the
corresponding holomorphic image is needed.
-/

public section
namespace LeanGeometry.Kahler

open Filter Set KAWA Topology
open Real (exp exp_pos tendsto_exp_neg_atTop_nhds_zero)
open scoped ContDiff Manifold

variable {m n : ℕ} {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [ChartedSpace (Fin n → ℂ) X]
local notation "W" => (Fin m → ℂ)
local notation "V" => (Fin n → ℂ)

/-- The homogeneous potential descends uniquely over any quotient whose
fibers are covered by compact connected holomorphic images. -/
theorem existsUnique_descended_potential (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    {U : ℝ → X → ℝ} {G : X → ℝ} {a : ℝ} (ha : 0 < a)
    (hU : TendstoLocallyUniformly U (fun x ↦ G x / a) atTop) (hg : Continuous G)
    (hd : ∀ (s : ℝ) (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℝ 2 (U s ∘ e.val.symm) z ∧ ∀ u v,
        exp (-2 * a * s) * pullbackPairing w (Φ s) e z u v =
          exp (-2 * a * s) * w.val e z ![u,v] + localDDC (U s ∘ e.val.symm) z ![u,v])
    (hp : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ (v : V) (s : ℝ),
      0 ≤ exp (-2 * a * s) * pullbackPairing w (Φ s) e z v (Complex.I • v))
    {D : Set X} (π : C(D,S)) (hπ : IsQuotientMap π)
    (Y : S → Type*) [∀ s, TopologicalSpace (Y s)] [∀ s, ChartedSpace (Fin m → ℂ) (Y s)]
    [∀ s, CompactSpace (Y s)] [∀ s, PreconnectedSpace (Y s)]
    (i : ∀ s, Y s → X) (hi : ∀ s, Continuous (i s))
    (hh : ∀ s (d : Chart m (Y s)) (e : Chart n X) z, z ∈ d.val.target →
      i s (d.val.symm z) ∈ e.val.source → ContDiffAt ℂ 2 (e.val ∘ i s ∘ d.val.symm) z)
    (hcover : ∀ s (x : D), π x = s → ∃ y, i s y = x) :
    ∃! b : C(S,ℝ), ∀ x : D, G x = b (π x) := by
  let g : C(D,ℝ) := ⟨fun x ↦ G x, hg.comp continuous_subtype_val⟩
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
  have hfac : Function.FactorsThrough g π := by
    intro x y hxy
    obtain ⟨u,hu⟩ := hcover _ x hxy
    obtain ⟨v,hv⟩ := hcover _ y rfl
    have h := eq_of_compact_holomorphic_image w hU (hg.div_const a) hexp
      (fun _ ↦ (exp_pos _).le) hb (i (π y)) (hi _) (hh _) u v
    rw [hu,hv] at h
    exact (div_left_inj₀ ha.ne').mp h
  let b := hπ.lift g hfac
  have he (x : D) : G x = b (π x) := (DFunLike.congr_fun (hπ.lift_comp g hfac) x).symm
  refine ⟨b,he,fun c hc ↦ ?_⟩
  ext s
  obtain ⟨x,rfl⟩ := hπ.surjective s
  exact (hc x).symm.trans (he x)

end LeanGeometry.Kahler
