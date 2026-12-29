module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Abel

/-! # Variation of radial parallel transport

Differentiate the linear transport equation with respect to the
endpoint of the ray. When curvature annihilates the transported vector,
the covariant variation satisfies the homogeneous transport equation.
-/

public section
namespace LeanGeometry.Kahler

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Symb" => (E →L[ℝ] E →L[ℝ] E)

private theorem mixed_deriv {W : E × ℝ → E} {G : E → E} {x : E} {t : ℝ}
    (hW : ContDiffAt ℝ 2 W (x,t)) (hG : DifferentiableAt ℝ G x)
    (h : ∀ᶠ z in 𝓝 x, HasDerivAt (fun s ↦ W (z,s)) (G z) t) (v : E) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun z ↦ W (z,s)) x v) (fderiv ℝ G x v) t := by
  let D := fderiv ℝ W
  let A := fderiv ℝ D (x,t)
  have hd := (hW.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt
  have hA (w : E × ℝ) : HasFDerivAt (fun p ↦ D p w) (A.flip w) (x,t) := by
    simpa [A, D] using hd.clm_apply (hasFDerivAt_const w (x,t))
  have hnear : ∀ᶠ p in 𝓝 (x,t), DifferentiableAt ℝ W p :=
    (hW.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt two_ne_zero
  have ht := (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t).continuousAt
  have hv : (fun z ↦ D (z,t) (0,1)) =ᶠ[𝓝 x] G := by
    filter_upwards [h, ht.eventually hnear] with z hz hz'
    have hw : DifferentiableAt ℝ W (z,t) := hz'
    have htv : HasDerivAt (fun s ↦ W (z,s)) (D (z,t) (0,1)) t :=
      (hw.hasFDerivAt.comp t (hasFDerivAt_prodMk_right z t)).hasDerivAt
    exact htv.unique hz
  have hxy := HasFDerivAt.comp (f := fun z : E ↦ (z,t)) x (hA (0,1))
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
  have hxy' := hG.hasFDerivAt.congr_of_eventuallyEq hv
  have he := hxy.unique hxy'
  have he' : A (v,0) (0,1) = fderiv ℝ G x v := DFunLike.congr_fun he v
  have hs : A (0,1) (v,0) = A (v,0) (0,1) := (hW.isSymmSndFDerivAt (by simp)).eq _ _
  rw [← he', ← hs]
  apply ((hA (v,0)).comp t (hasFDerivAt_prodMk_right x t)).hasDerivAt.congr_of_eventuallyEq
  filter_upwards [(hasFDerivAt_prodMk_right (𝕜 := ℝ) x t).continuousAt.eventually hnear]
    with s hs'
  have hw : DifferentiableAt ℝ W (x,s) := hs'
  have hp : HasFDerivAt (fun z ↦ W (z,s)) ((D (x,s)).comp
      (ContinuousLinearMap.inl ℝ E ℝ)) x := hw.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x s)
  rw [hp.fderiv]
  rfl

private theorem endpoint_deriv {A : E → Symb} {W : E × ℝ → E} {x y : E} {t : ℝ}
    (hA : DifferentiableAt ℝ A (y + t • (x - y))) (hW : ContDiffAt ℝ 2 W (x,t))
    (h : ∀ᶠ z in 𝓝 x, HasDerivAt (fun s ↦ W (z,s))
      (-A (y + t • (z - y)) (z - y) (W (z,t))) t)
    (v : E) :
    let c := y + t • (x - y)
    let d := x - y
    let w := W (x,t)
    let z := fderiv ℝ (fun p ↦ W (p,t)) x v
    HasDerivAt (fun s ↦ fderiv ℝ (fun p ↦ W (p,s)) x v)
      (-(A c d z + (A c v w + fderiv ℝ A c (t • v) d w))) t := by
  have hx : DifferentiableAt ℝ (fun p ↦ W (p,t)) x :=
    (hW.differentiableAt two_ne_zero).comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t).differentiableAt
  have ha := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const y
  have hb := ((ha.const_smul t).const_add y)
  have hg := (((hA.hasFDerivAt.comp x hb).clm_apply ha).clm_apply hx.hasFDerivAt).neg
  have hm := mixed_deriv hW hg.differentiableAt h v
  rw [hg.fderiv] at hm
  exact hm

private theorem gamma_deriv {A : E → Symb} {W : E × ℝ → E} {x y : E} {t : ℝ}
    (hA : DifferentiableAt ℝ A (y + t • (x - y)))
    (h : ∀ᶠ z in 𝓝 x, HasDerivAt (fun s ↦ W (z,s))
      (-A (y + t • (z - y)) (z - y) (W (z,t))) t)
    (v : E) :
    let c := y + t • (x - y)
    let d := x - y
    let w := W (x,t)
    HasDerivAt (fun s : ℝ ↦ A (y + s • d) v (W (x,s)))
      (A c v (-A c d w) + fderiv ℝ A c d v w) t := by
  intro c d w
  have hd : HasDerivAt (fun s : ℝ ↦ y + s • d) d t := by
    simpa using ((hasDerivAt_id' t).smul_const d).const_add y
  have hk : HasDerivAt (fun s : ℝ ↦ A (y + s • d)) (fderiv ℝ A c d) t :=
    HasFDerivAt.comp_hasDerivAt (l := A) (f := fun s : ℝ ↦ y + s • (x - y)) t
      hA.hasFDerivAt hd
  have he := (hk.clm_apply (hasDerivAt_const t v)).clm_apply h.self_of_nhds
  simp only [map_zero, add_zero] at he
  rw [add_comm (A c v _)]
  exact he

/-- On the family of rays from y to nearby endpoints x, the covariant
derivative in the endpoint direction v is transported whenever the
curvature annihilates the transported section. -/
theorem hasDerivAt_radial_parallel_variation {A : E → Symb} {W : E × ℝ → E} {x y : E} {t : ℝ}
    (hA : DifferentiableAt ℝ A (y + t • (x - y))) (hW : ContDiffAt ℝ 2 W (x,t))
    (h : ∀ᶠ z in 𝓝 x, HasDerivAt (fun s ↦ W (z,s))
      (-A (y + t • (z - y)) (z - y) (W (z,t))) t)
    (hR : let c := y + t • (x - y)
          ∀ u v, fderiv ℝ A c u v (W (x,t)) + A c u (A c v (W (x,t))) -
            (fderiv ℝ A c v u (W (x,t)) + A c v (A c u (W (x,t)))) = 0) (v : E) :
    let U := fun s : ℝ ↦ fderiv ℝ (fun z ↦ W (z,s)) x v +
      s • A (y + s • (x - y)) v (W (x,s))
    HasDerivAt U (-A (y + t • (x - y)) (x - y) (U t)) t := by
  let c := y + t • (x - y)
  let d := x - y
  let w := W (x,t)
  let z := fderiv ℝ (fun p ↦ W (p,t)) x v
  have h₁ := endpoint_deriv hA hW h v
  have h₂ := gamma_deriv hA h v
  dsimp only at h₁ h₂
  have h₃ := h₁.add ((hasDerivAt_id' t).smul h₂)
  have he : fderiv ℝ A c d v w + A c d (A c v w) =
      fderiv ℝ A c v d w + A c v (A c d w) := sub_eq_zero.mp (hR d v)
  have hs := congrArg (t • ·) he
  simp only [smul_add] at hs
  intro U
  convert h₃ using 1
  change -(A c d (z + t • A c v w)) =
    -(A c d z + (A c v w + fderiv ℝ A c (t • v) d w)) +
      (t • (A c v (-A c d w) + fderiv ℝ A c d v w) + (1 : ℝ) • A c v w)
  rw [map_add, map_smul, map_smul, _root_.smul_apply, _root_.smul_apply, one_smul,
    map_neg, smul_add, smul_neg, eq_sub_iff_add_eq.mpr hs]
  abel

end LeanGeometry.Kahler
