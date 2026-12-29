module

public import LeanGeometry.Geometry.Kahler.VolumeRicci
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Curvature in a holomorphic family of density frames

A positive volume in the ambient frame pulls back with the squared
modulus of the full holomorphic Jacobian. Its logarithm contributes no
curvature. This gives the joint horizontal and vertical curvature on
every product chart of a local trivialization.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Filter Set Function
open scoped Manifold ContDiff Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))

variable {n m d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X]

/-- Pullback of the anticanonical metric in a holomorphic frame with any
local multiplier. Positivity of the resulting coefficient forces the
multiplier to be nonzero at the evaluation point. -/
theorem curvature_of_log_density_germ (Θ : PositiveVolume n X) (q : Chart n X)
    {z : V(m)} {H : V(m) → V(n)} {j : V(m) → ℂ} {ρ : V(m) → ℝ}
    (hH : ContDiffAt ℂ ω H z) (hq : H z ∈ q.val.target)
    (hj : ContDiffAt ℂ ω j z) (hp : 0 < ρ z)
    (he : ρ =ᶠ[𝓝 z] fun u ↦ normSq (j u) * Θ.density q (H u)) :
    ContDiffAt ℝ ∞ (Real.log ∘ ρ) z ∧ ∀ a b,
      -(localDDC (Real.log ∘ ρ) z ![a,b]) =
        (ricciVolume Θ).val q (H z) ![fderiv ℂ H z a,fderiv ℂ H z b] := by
  have hj₀ : j z ≠ 0 := by
    intro h
    rw [he.eq_of_nhds, h, map_zero, zero_mul] at hp
    exact (lt_irrefl _ hp)
  have hlog : Real.log ∘ ρ =ᶠ[𝓝 z]
      (fun u ↦ Real.log (normSq (j u))) + ((Real.log ∘ Θ.density q) ∘ H) := by
    filter_upwards [he, hj.continuousAt.eventually_ne hj₀,
      hH.continuousAt.tendsto.eventually (q.val.open_target.eventually_mem hq)] with u hu hju hqu
    simp only [comp_apply, Pi.add_apply]
    rw [hu, Real.log_mul (normSq_pos.mpr hju).ne' (Θ.positive q _ hqu).ne']
  have h₁ := contDiffAt_log_normSq hj hj₀
  have hs := volume_log_smooth Θ q hq
  have h₂ := hs.comp z ((hH.of_le (m := ∞) (by simp)).restrict_scalars ℝ)
  refine ⟨(h₁.add h₂).congr_of_eventuallyEq hlog, fun a b ↦ ?_⟩
  rw [ricciVolume_apply _ q hq, ContinuousAlternatingMap.neg_apply, neg_inj, localDDC_congr hlog]
  unfold localDDC
  rw [extDeriv_dC_add (h₁.of_le (by simp)) (h₂.of_le (by simp)),
    extDeriv_dC_log_normSq_zero hj hj₀, zero_add]
  exact extDeriv_dC_comp_complex (hs.of_le (by simp)) (hH.of_le (by simp)) a b

variable {N : Type*} [TopologicalSpace N] [ChartedSpace V(r) N]

/-- In a holomorphic trivialization the full curvature of the joint
family of fiber densities is the ambient curvature. In particular all
base directions and mixed entries use the same anticanonical metric. -/
theorem directFamily_log_density_curvature (P : V(n) ≃L[ℂ] (V(d) × V(r)))
    (Θ : PositiveVolume n X) (T : V(d) × N → X) (Ω : V(d) → PositiveVolume r N)
    {s : Set V(d)} (hs : IsOpen s) (hc : ∀ y ∈ s, ∀ x, ContinuousAt T (y,x))
    (hΩ : ∀ y ∈ s, ∀ (e : Chart r N) (v : V(r)), v ∈ e.val.target →
      ∀ q : Chart n X, T (y,e.val.symm v) ∈ q.val.source →
        let F := fun p : V(d) × V(r) ↦ q.val (T (p.1,e.val.symm p.2))
        ContDiffAt ℂ ω F (y,v) ∧
          (Ω y).density e v =
            normSq (fderiv ℂ (F ∘ P) (P.symm (y,v))).toLinearMap.det *
              Θ.density q (F (y,v)))
    (e : Chart r N) {p : V(n)} (hy : (P p).1 ∈ s) (hz : (P p).2 ∈ e.val.target)
    (q : Chart n X) (hq : T ((P p).1,e.val.symm (P p).2) ∈ q.val.source) :
    let g := fun b : V(n) ↦ Real.log ((Ω (P b).1).density e (P b).2)
    let H := fun b : V(n) ↦ q.val (T ((P b).1,e.val.symm (P b).2))
    ContDiffAt ℝ ∞ g p ∧ ∀ a b,
      -(localDDC g p ![a,b]) =
        (ricciVolume Θ).val q (H p) ![fderiv ℂ H p a,fderiv ℂ H p b] := by
  intro g H
  let ρ := fun b : V(n) ↦ (Ω (P b).1).density e (P b).2
  let j := fun b : V(n) ↦ (fderiv ℂ H b).toLinearMap.det
  have hH : ContDiffAt ℂ ω H p := (hΩ _ hy e _ hz q hq).1.comp p
    (f := P) P.contDiff.contDiffAt
  have hj : ContDiffAt ℂ ω j p := by
    have hd := hH.fderiv_right (m := ω) (by simp)
    simp only [j, ← LinearMap.det_toMatrix', Matrix.det_apply']
    refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ ?_)
    exact contDiffAt_pi.mp (hd.clm_apply (contDiffAt_const (c := Pi.single i 1))) (σ i)
  have hc' : ContinuousAt (fun b ↦ T ((P b).1,e.val.symm (P b).2)) p :=
    (hc _ hy _).comp (f := fun b ↦ ((P b).1,e.val.symm (P b).2))
      (P.continuous.fst.continuousAt.prodMk_nhds
        ((e.val.continuousAt_symm hz).comp (f := fun b ↦ (P b).2) P.continuous.snd.continuousAt))
  refine curvature_of_log_density_germ (ρ := ρ) Θ q hH (q.val.map_source hq) hj
    ((Ω _).positive e _ hz) ?_
  filter_upwards [P.continuous.fst.continuousAt.tendsto.eventually (hs.eventually_mem hy),
    P.continuous.snd.continuousAt.tendsto.eventually (e.val.open_target.eventually_mem hz),
    hc'.tendsto.eventually (q.val.open_source.eventually_mem hq)] with b hb hv ht
  have h := (hΩ _ hb e _ hv q ht).2
  rw [Prod.mk.eta, P.symm_apply_apply] at h
  exact h

end LeanGeometry.Kahler
