module

public import LeanGeometry.Bridges.Kahler.ShrinkerTorusIsotropy
import LeanGeometry.Bridges.Kahler.RotatedGradientPairing
import LeanGeometry.Geometry.Complex.HolomorphicChartLimit
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

/-! # Fixed tangent vectors of the torus isotropy group

At a common fixed point, holomorphic convergence gives continuity of the
differential action. Its fixed vectors are exactly those annihilated by the
infinitesimal action of every direction generating the subgroup.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Set Filter Multiplicative
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)
local notation "M" => 𝓘(ℂ, V)
local notation "J" => 𝓘(ℝ, V)

omit [IsManifold M ω X] in
private theorem mdifferentiable_of_holomorphic {F : X → X} (h : ContMDiff M M ω F) :
    MDifferentiable J J F := by
  intro x
  obtain ⟨hc, hd⟩ := contMDiffAt_iff.mp (h x)
  exact (contMDiffAt_iff.mpr
    ⟨hc, (hd.of_le (m := ∞) (by simp)).restrict_scalars ℝ⟩ :
      ContMDiffAt J J ∞ F x).mdifferentiableAt (by simp)

/-- The action on each tangent vector varies continuously at a common fixed point.
This uses only a continuous family of holomorphic maps. -/
theorem continuous_mfderiv_smul_of_fixed {A : Type*} [TopologicalSpace A] [SMul A X]
    [ContinuousSMul A X] (hh : ∀ g : A, ContMDiff M M ω (fun x : X ↦ g • x))
    {p : X} (hfix : ∀ g : A, g • p = p) (v : V) :
    Continuous (fun g : A ↦ (mfderiv J J (fun x : X ↦ g • x) p v : V)) := by
  let q := achart V p
  have hp : p ∈ q.val.source := mem_chart_source _ _
  let F : A → X → X := fun g x ↦ g • x
  have hq (g : A) : F g (q.val.symm (q.val p)) ∈ q.val.source := by
    rw [q.val.left_inv hp, show F g p = p from hfix g]
    exact hp
  have hd (g : A) (z : V) (hz : z ∈ q.val.target) (hg : F g (q.val.symm z) ∈ q.val.source) :
      DifferentiableAt ℂ (q.val ∘ F g ∘ q.val.symm) z :=
    (contDiffAt_comp_charts (hh g) q q hz hg).differentiableAt (by simp)
  have he (g : A) : (mfderiv J J (F g) p v : V) =
      fderiv ℂ (q.val ∘ F g ∘ q.val.symm) (q.val p) v := by
    have hg : MDifferentiable J J (F g) := mdifferentiable_of_holomorphic (hh g)
    rw [(hg p).mfderiv_abuse, ModelWithCorners.range_eq_univ, fderivWithin_univ]
    change fderiv ℝ (chartAt V (F g p) ∘ F g ∘ q.val.symm) (q.val p) v = _
    rw [show F g p = p from hfix g]
    erw [(hd g _ (q.val.map_source hp) (hq g)).fderiv_restrictScalars ℝ]
    rfl
  change Continuous (fun g : A ↦ (mfderiv J J (F g) p v : V))
  simp_rw [he]
  rw [continuous_iff_continuousAt]
  intro g
  have ht (x : X) : Tendsto (fun a : A × X ↦ F a.1 a.2)
      (𝓝 g ×ˢ 𝓝 x) (𝓝 (F g x)) := tendsto_fst.smul tendsto_snd
  exact (holomorphic_chart_limit (F := F) (R := F g) (hh g).continuous ht q q
    (Eventually.of_forall hd) (q.val.map_source hp) (hq g)).2 v

namespace torusIsotropy

variable {k : ℕ} {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [MulAction G X] [ContinuousSMul G X]
    (e : G ≃ₜ* (Fin k → Circle)) (H : Submodule ℝ (Fin k → ℝ))
    (hh : ∀ g : G, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun x : X ↦ g • x))
    {p : X} (hfix : ∀ g : torusIsotropy e H, g • p = p)

include hh hfix in
/-- Tangent invariance under the closure is equivalent to invariance along all
its generating rays. -/
theorem mfderiv_eq_self_iff_ray (v : V) :
    (∀ g : torusIsotropy e H, (mfderiv J J (fun x : X ↦ g • x) p v : V) = v) ↔
      ∀ (ξ : H) (t : ℝ), (mfderiv J J (torusFlow X e ξ.val t) p v : V) = v :=
  forall_eq_iff_ray e H (continuous_mfderiv_smul_of_fixed (fun g ↦ hh g.val) hfix v) v

include hh hfix in
/-- To test tangent invariance it suffices to differentiate at time zero in each
direction of the subspace, even if the exponential image is not closed. -/
theorem mfderiv_eq_self_iff_hasDerivAt_zero (v : V) :
    (∀ g : torusIsotropy e H, (mfderiv J J (fun x : X ↦ g • x) p v : V) = v) ↔
      ∀ ξ : H, HasDerivAt (fun t ↦ (mfderiv J J (torusFlow X e ξ.val t) p v : V)) 0 0 := by
  rw [mfderiv_eq_self_iff_ray e H hh hfix]
  constructor
  · intro h ξ
    exact (hasDerivAt_const _ v).congr_of_eventuallyEq (Eventually.of_forall (h ξ))
  intro h ξ t
  let Φ := torusFlow X e ξ.val
  let D : ℝ → V →L[ℝ] V := fun s ↦ mfderiv J J (Φ s) p
  have hd (s : ℝ) : MDifferentiable J J (Φ s) :=
    mdifferentiable_of_holomorphic (hh (e.symm (torusOneParameter ξ.val (ofAdd s))))
  have hmul (s r : ℝ) : D (s + r) v = D s (D r v) := by
    have hf : Φ r p = p := hfix (ray e H ξ (ofAdd r))
    have he : Φ (s + r) = Φ s ∘ Φ r := funext (Φ.map_add s r)
    change (mfderiv J J (Φ (s + r)) p v : V) = _
    rw [he]
    exact mfderiv_comp_apply_of_eq p (hd s p) (hd r p) hf v
  have hz (s : ℝ) : HasDerivAt (fun r ↦ D r v) 0 s := by
    have hs : HasDerivAt (fun r ↦ D (r - s) v) 0 s :=
      HasDerivAt.comp_sub_const s s (by rw [sub_self]; exact h ξ :
        HasDerivAt (fun r ↦ D r v) 0 (s - s))
    have ha := (D s).hasFDerivAt.comp_hasDerivAt s hs
    rw [map_zero] at ha
    apply ha.congr_of_eventuallyEq
    exact Eventually.of_forall fun r ↦ by
      rw [Function.comp_apply, ← hmul, add_sub_cancel]
  have he := is_const_of_deriv_eq_zero (fun r ↦ (hz r).differentiableAt)
    (fun r ↦ (hz r).deriv) t 0
  have h0 : Φ 0 = id := funext Φ.map_zero_apply
  refine he.trans ?_
  change (mfderiv J J (Φ 0) p v : V) = v
  rw [h0, mfderiv_id]
  rfl

end torusIsotropy
end LeanGeometry.Kahler
