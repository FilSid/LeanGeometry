module

public import LeanGeometry.Geometry.Kahler.FiberVarianceDivergence

/-! # Commuting ∂̄ with holomorphic divergence

For an arbitrary real log density, the commutator is its Levi matrix
acting on the field. In the geometric application the negative of
this Levi matrix is the curvature of the given volume.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex Filter
open scoped ContDiff Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

private theorem bar_mul {f g : V → ℂ} {z : V}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (v : V) :
    wirtingerBar (fun y ↦ f y * g y) z v =
      wirtingerBar f z v * g z + f z * wirtingerBar g z v := by
  rw [wirtingerBar, fderiv_fun_mul hf hg, wirtingerBar, wirtingerBar]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private theorem bar_add {f g : V → ℂ} {z : V}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (v : V) :
    wirtingerBar (fun y ↦ f y + g y) z v = wirtingerBar f z v + wirtingerBar g z v := by
  rw [wirtingerBar, fderiv_fun_add hf hg, wirtingerBar, wirtingerBar]
  simp only [_root_.add_apply, smul_eq_mul]
  ring

private theorem bar_sum {f : Fin n → V → ℂ} {z : V}
    (hf : ∀ i, DifferentiableAt ℝ (f i) z) (v : V) :
    wirtingerBar (fun y ↦ ∑ i, f i y) z v = ∑ i, wirtingerBar (f i) z v := by
  unfold wirtingerBar
  rw [fderiv_fun_sum (fun i _ ↦ hf i)]
  simp only [_root_.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]

private theorem div_sum {L : V → ℝ} {Z : V → V} {z : V}
    (hL : DifferentiableAt ℝ L z) (hZ : DifferentiableAt ℝ Z z) :
    fiberDivergence L Z z =
      ∑ i, (wirtinger (fun y ↦ Z y i) z (Pi.single i 1) +
        wirtinger (ofRealCLM ∘ L) z (Pi.single i 1) * Z z i) := by
  rw [fiberDivergence, ← partialCoeffs_dotProduct, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg₂ (· + ·) ?_ (congrArg (· * Z z i) ?_)
  · exact (wirtinger_comp_clm (ContinuousLinearMap.proj i : V →L[ℂ] ℂ) hZ _).symm
  · change holomorphicPart (fderiv ℝ L z) (Pi.single i 1) =
      wirtinger (fun y ↦ (L y : ℂ)) z (Pi.single i 1)
    rw [wirtinger_eq_ofReal hL]
    apply Complex.ext <;>
      simp [holomorphicPart, smul_eq_mul, inv_mul_eq_div, div_ofNat_re, div_ofNat_im]

/-- The derivative of a complex divergence picks up the curvature term. -/
theorem wirtingerBar_fiberDivergence {L : V → ℝ} {Z : V → V} {z : V}
    (hL : ContDiffAt ℝ 2 L z) (hZ : ContDiffAt ℝ 2 Z z) (j : Fin n) :
    wirtingerBar (fiberDivergence L Z) z (Pi.single j 1) =
      fiberDivergence L (fun y ↦ wirtingerBar Z y (Pi.single j 1)) z +
      (leviMatrix (fderiv ℝ (fderiv ℝ L) z) *ᵥ Z z) j := by
  let v : V := Pi.single j 1
  let W (y : V) := wirtingerBar Z y v
  let F (i : Fin n) (y : V) := Z y i
  let H (i : Fin n) (y : V) := wirtinger (ofRealCLM ∘ L) y (Pi.single i 1)
  let D (i : Fin n) (y : V) := wirtinger (F i) y (Pi.single i 1)
  let T (i : Fin n) (y : V) := D i y + H i y * F i y
  have he : fiberDivergence L Z =ᶠ[𝓝 z] fun y ↦ ∑ i, T i y := by
    filter_upwards [hL.eventually (by simp), hZ.eventually (by simp)] with y hy hy'
    exact div_sum (hy.differentiableAt (by simp)) (hy'.differentiableAt (by simp))
  have hf (i : Fin n) : ContDiffAt ℝ 2 (F i) z := contDiffAt_pi.mp hZ i
  have hh (i : Fin n) : DifferentiableAt ℝ (H i) z :=
    differentiableAt_wirtinger (ofRealCLM.contDiff.contDiffAt.comp z hL) _
  have hd (i : Fin n) : DifferentiableAt ℝ (D i) z := differentiableAt_wirtinger (hf i) _
  have hdf (i : Fin n) := (hf i).differentiableAt (by simp)
  have ht (i : Fin n) : DifferentiableAt ℝ (T i) z := (hd i).add ((hh i).mul (hdf i))
  have hw : DifferentiableAt ℝ W z := by
    have hp := (hZ.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
    exact ((hp.clm_apply (differentiableAt_const v)).add
      ((hp.clm_apply (differentiableAt_const (I • v))).const_smul I)).const_smul (2 : ℂ)⁻¹
  have he' : wirtingerBar (fiberDivergence L Z) z v = ∑ i, wirtingerBar (T i) z v := by
    rw [← bar_sum ht, wirtingerBar, wirtingerBar, he.fderiv_eq]
  change wirtingerBar (fiberDivergence L Z) z v = fiberDivergence L W z + _
  rw [he', div_sum (hL.differentiableAt (by simp)) hw, mulVec, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb : (fun y ↦ wirtingerBar (F i) y v) =ᶠ[𝓝 z] fun y ↦ W y i := by
    filter_upwards [hZ.eventually (by simp)] with y hy
    exact wirtingerBar_comp_clm (ContinuousLinearMap.proj i : V →L[ℂ] ℂ)
      (hy.differentiableAt (by simp)) v
  have hd' : wirtingerBar (D i) z v = wirtinger (fun y ↦ W y i) z (Pi.single i 1) := by
    refine (wirtingerBar_wirtinger_comm (hf i) v (Pi.single i 1)).trans ?_
    rw [wirtinger, wirtinger, hb.fderiv_eq]
  have hh' : wirtingerBar (H i) z v = leviMatrix (fderiv ℝ (fderiv ℝ L) z) j i :=
    (leviMatrix_eq_wirtingerBar_wirtinger hL j i).symm
  change wirtingerBar (fun y ↦ D i y + H i y * F i y) z v =
    wirtinger (fun y ↦ W y i) z (Pi.single i 1) + H i z * W z i +
      leviMatrix (fderiv ℝ (fderiv ℝ L) z) j i * F i z
  have hhf : wirtingerBar (F i) z v = W z i := hb.self_of_nhds
  rw [bar_add (hd i) ((hh i).fun_mul (hdf i)), bar_mul (hh i) (hdf i),
    hd', hh', hhf]
  ring

end LeanGeometry.Kahler
