module

public import LeanGeometry.Geometry.Kahler.HorizontalParallelRadialVariation
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import DifferentialGeometry.Analysis.ODE.Flow.LinearODE.Parametric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith

/-! # Parallel extension in a flat subbundle

Integrate the linear transport equation on short straight segments in a
chart. A parallel endomorphism fixes the transported vectors if it fixes
their initial values. Vanishing curvature there implies that the endpoint
variation is parallel along every ray. It starts at zero, so the endpoint
section is parallel in every direction.
-/

public section
namespace LeanGeometry.Kahler

open DifferentialGeometry.Analysis.ODE.Flow Filter Metric Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Symb" => (E →L[ℝ] E →L[ℝ] E)
local notation "J" => Ioo (-1 : ℝ) 2

private theorem ray_mem {x y : E} {r t : ℝ} (hx : x ∈ ball y (r / 2)) (ht : t ∈ J) :
    y + t • (x - y) ∈ ball y r := by
  have ht' : ‖t‖ ≤ 2 := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith only [ht.1], ht.2.le⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
  rw [mem_ball, dist_eq_norm] at hx
  exact (mul_le_mul_of_nonneg_right ht' (norm_nonneg _)).trans_lt (by linarith only [hx])

private theorem fixed_transport {A : E → Symb} {P : E → E →L[ℝ] E}
    {x y : E} {W : ℝ → E}
    (hA : ContinuousOn (fun t : ℝ ↦ -A (y + t • (x - y)) (x - y)) J)
    (hW : ∀ t ∈ J, HasDerivAt W (-A (y + t • (x - y)) (x - y) (W t)) t)
    (hP : ∀ t ∈ J, let z := y + t • (x - y)
      DifferentiableAt ℝ P z ∧ ∀ u v, fderiv ℝ P z u v + A z u (P z v) = P z (A z u v))
    (hp : P y (W 0) = W 0) :
    ∀ t ∈ J, P (y + t • (x - y)) (W t) = W t := by
  let Q := fun t : ℝ ↦ P (y + t • (x - y)) (W t)
  have hQ (t : ℝ) (ht : t ∈ J) :
      HasDerivAt Q (-A (y + t • (x - y)) (x - y) (Q t)) t := by
    let z := y + t • (x - y)
    let d := x - y
    have hc : HasDerivAt (fun s : ℝ ↦ y + s • d) d t := by
      simpa using ((hasDerivAt_id' t).smul_const d).const_add y
    have hd := HasFDerivAt.comp_hasDerivAt (l := P) (f := fun s : ℝ ↦ y + s • d)
      t (hP t ht).1.hasFDerivAt hc
    have hb := hd.clm_apply (hW t ht)
    have he : fderiv ℝ P z d (W t) + P z (-A z d (W t)) = -A z d (Q t) := by
      rw [map_neg, ← sub_eq_add_neg, ← (hP t ht).2 d (W t), sub_add_cancel_left]
    rw [← he]
    exact hb
  have h0 : (0 : ℝ) ∈ J := by norm_num
  have he : Q 0 = W 0 := by simpa only [Q, zero_smul, add_zero] using hp
  exact fun t ht ↦ linearODE_unique_on_Ioo (Z₁ := Q) (Z₂ := W) h0 hA hQ hW he ht

private theorem radial_endpoint {A : E → Symb} {W : E × ℝ → E} {x y : E}
    {U : Set E} (ho : IsOpen U) (hx : x ∈ U)
    (hA : ∀ t ∈ J, DifferentiableAt ℝ A (y + t • (x - y)))
    (ha : ContinuousOn (fun t : ℝ ↦ -A (y + t • (x - y)) (x - y)) J)
    (hW : ContDiffOn ℝ ∞ W (U ×ˢ J)) {p : E} (hi : ∀ z, W (z,0) = p)
    (hd : ∀ z ∈ U, ∀ t ∈ J, HasDerivAt (fun s ↦ W (z,s))
      (-A (y + t • (z - y)) (z - y) (W (z,t))) t)
    (hR : ∀ t ∈ J, let c := y + t • (x - y)
          ∀ u v, fderiv ℝ A c u v (W (x,t)) + A c u (A c v (W (x,t))) -
            (fderiv ℝ A c v u (W (x,t)) + A c v (A c u (W (x,t)))) = 0) (v : E) :
    fderiv ℝ (fun z ↦ W (z,1)) x v + A x v (W (x,1)) = 0 := by
  let Z := fun s : ℝ ↦ fderiv ℝ (fun z ↦ W (z,s)) x v + s • A (y + s • (x - y)) v (W (x,s))
  have hz (t : ℝ) (ht : t ∈ J) :
      HasDerivAt Z (-A (y + t • (x - y)) (x - y) (Z t)) t :=
    hasDerivAt_radial_parallel_variation (W := W) (hA t ht)
      ((hW.contDiffAt ((ho.prod isOpen_Ioo).mem_nhds ⟨hx, ht⟩)).of_le (by simp))
      ((ho.eventually_mem hx).mono fun z hz ↦ hd z hz t ht) (hR t ht) v
  have h0 : (0 : ℝ) ∈ J := by norm_num
  have h1 : (1 : ℝ) ∈ J := by norm_num
  have he : Z 0 = 0 := by
    simp only [Z, zero_smul, add_zero, funext hi, fderiv_const_apply, _root_.zero_apply]
  have hc (t : ℝ) (_ : t ∈ J) :
      HasDerivAt (fun _ : ℝ ↦ (0 : E)) (-A (y + t • (x - y)) (x - y) 0) t := by
    rw [map_zero, neg_zero]
    exact hasDerivAt_const _ _
  simpa only [Z, one_smul, add_sub_cancel] using
    (linearODE_unique_on_Ioo (Z₁ := Z) (Z₂ := fun _ ↦ 0) h0 ha hz hc he h1)

/-- Every vector fixed by a parallel endomorphism extends locally to a
parallel field if curvature annihilates the fixed vectors. The open ball
of extension is common to all the initial values. -/
theorem exists_local_parallel_of_curvature_zero [FiniteDimensional ℝ E] [CompleteSpace E]
    (A : E → Symb) (P : E → E →L[ℝ] E) {V : Set E} (hV : IsOpen V)
    (hA : ∀ x ∈ V, ContDiffAt ℝ ∞ A x)
    (hP : ∀ x ∈ V, DifferentiableAt ℝ P x ∧
      ∀ u v, fderiv ℝ P x u v + A x u (P x v) = P x (A x u v))
    (hR : ∀ x ∈ V, ∀ p, P x p = p → ∀ u v,
      fderiv ℝ A x u v p + A x u (A x v p) - (fderiv ℝ A x v u p + A x v (A x u p)) = 0)
    {y : E} (hy : y ∈ V) :
    ∃ U : Set E, IsOpen U ∧ IsPreconnected U ∧ y ∈ U ∧ U ⊆ V ∧
      ∀ p, P y p = p → ∃ W : E → E, W y = p ∧ ContDiffOn ℝ ∞ W U ∧
        ∀ x ∈ U, P x (W x) = W x ∧ ∀ v, fderiv ℝ W x v + A x v (W x) = 0 := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hV y hy
  let U := ball y (r / 2)
  have ho : IsOpen U := isOpen_ball
  have hn : y ∈ U := mem_ball_self (half_pos hr)
  have hu : U ⊆ V := (ball_subset_ball (half_le_self hr.le)).trans hb
  have h0 : (0 : ℝ) ∈ J := by norm_num
  have h1 : (1 : ℝ) ∈ J := by norm_num
  have hm {x t} (hx : x ∈ U) (ht : t ∈ J) : y + t • (x - y) ∈ V :=
    hb (ray_mem hx ht)
  let B : E → ℝ → E →L[ℝ] E := fun x t ↦ -A (y + t • (x - y)) (x - y)
  have hB : ContDiffOn ℝ ∞ (Function.uncurry B) (U ×ˢ J) := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    have hc : ContDiffAt ℝ ∞ (fun p : E × ℝ ↦ p.1 - y) (x,t) :=
      contDiffAt_fst.sub contDiffAt_const
    have hd : ContDiffAt ℝ ∞ (fun p : E × ℝ ↦ y + p.2 • (p.1 - y)) (x,t) :=
      contDiffAt_const.add (contDiffAt_snd.smul hc)
    exact (((hA _ (hm hx ht)).comp (x,t) hd).clm_apply hc).neg.contDiffWithinAt
  have hcont (x) (hx : x ∈ U) : ContinuousOn (B x) J :=
    hB.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht ↦ ⟨hx, ht⟩)
  refine ⟨U, ho, (convex_ball y _).isPreconnected, hn, hu, fun p hp ↦ ?_⟩
  let W := Function.uncurry (linearODESolution B (-1) 2 0 (fun _ ↦ p))
  have hi (x : E) : W (x,0) = p := linearODESolution_initial _ _ _ _ _ _
  have hW : ContDiffOn ℝ ∞ W (U ×ˢ J) :=
    linearODESolution_contDiffOn_top h0 ho hB contDiffOn_const
  have hd (x : E) (hx : x ∈ U) (t : ℝ) (ht : t ∈ J) :
      HasDerivAt (fun s ↦ W (x,s)) (-A (y + t • (x - y)) (x - y) (W (x,t))) t :=
    linearODESolution_hasDerivAt (Z₀ := fun _ ↦ p) h0 hB.continuousOn hx ht
  have hfix (x : E) (hx : x ∈ U) (t : ℝ) (ht : t ∈ J) :
      P (y + t • (x - y)) (W (x,t)) = W (x,t) :=
    fixed_transport (W := fun s ↦ W (x,s)) (hcont x hx) (hd x hx)
      (fun _ hs ↦ hP _ (hm hx hs)) (by rw [hi, hp]) t ht
  refine ⟨fun x ↦ W (x,1), ?_, ?_, fun x hx ↦ ⟨?_, ?_⟩⟩
  · have hc (t) (_ : t ∈ J) : HasDerivAt (fun _ : ℝ ↦ p) (B y t p) t := by
      simp only [B, sub_self, map_zero, neg_zero, _root_.zero_apply]
      exact hasDerivAt_const _ _
    exact linearODE_unique_on_Ioo (Z₁ := fun s ↦ W (y,s)) (Z₂ := fun _ ↦ p)
      h0 (hcont y hn) (hd y hn) hc (hi y) h1
  · exact hW.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hx ↦ ⟨hx, h1⟩)
  · simpa only [one_smul, add_sub_cancel] using hfix x hx 1 h1
  · exact radial_endpoint (A := A) (W := W) (y := y) ho hx
      (fun _ ht ↦ (hA _ (hm hx ht)).differentiableAt (by simp))
      (hcont x hx) hW hi hd (fun s hs ↦ hR _ (hm hx hs) _ (hfix x hx s hs))

end LeanGeometry.Kahler
