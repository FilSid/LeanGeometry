module

public import LeanGeometry.GMT.QValued.DLSVariationMap
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! # DLS (3.4) and approximate differentiation of outer variations -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {ψ : Source m × Source n → Source n} {C : ℝ≥0} {t : ℝ}

/-- The spatial and vertical differential bounds in (3.4).
The separate growth condition on the value is unnecessary here. -/
@[expose] def DLSOuterField (ψ : Source m × Source n → Source n) (C : ℝ≥0) : Prop :=
  ContDiff ℝ 1 ψ ∧
  (∀ x u, ‖fderiv ℝ (fun y => ψ (y,u)) x‖ ≤ C * (1 + ‖u‖)) ∧
  ∀ x u, ‖fderiv ℝ (fun v => ψ (x,v)) u‖ ≤ C

/-- The perturbed map at parameter t. -/
@[expose] def dlsOuterVariation (ψ : Source m × Source n → Source n)
    (t : ℝ) (f : Source m → Sym (Source n) Q) (x : Source m) : Sym (Source n) Q :=
  (f x).map (fun u => u + t • ψ (x,u))

/-- The first-order change of a sheet derivative. -/
@[expose] def dlsOuterDifferential (ψ : Source m × Source n → Source n)
    (x : Source m) (u : Source n) (A : Source m →L[ℝ] Source n) :
    Source m →L[ℝ] Source n :=
  fderiv ℝ (fun y => ψ (y,u)) x + (fderiv ℝ (fun v => ψ (x,v)) u).comp A

theorem DLSOuterField.lipschitz_right (h : DLSOuterField ψ C) (x : Source m) :
    LipschitzWith C (fun v => ψ (x,v)) :=
  lipschitzWith_of_nnnorm_fderiv_le
    (fun u => ((h.1.differentiable one_ne_zero _).hasFDerivAt.comp u
      (hasFDerivAt_prodMk_right x u)).differentiableAt)
    (fun u => NNReal.coe_le_coe.mp (h.2.2 x u))

theorem DLSOuterField.lipschitz_left (h : DLSOuterField ψ C) (u : Source n) :
    LipschitzWith (C * (1 + ‖u‖₊)) (fun x => ψ (x,u)) := by
  apply lipschitzWith_of_nnnorm_fderiv_le
    (fun x => ((h.1.differentiable one_ne_zero _).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left x u)).differentiableAt)
  intro x
  exact NNReal.coe_le_coe.mp (by simpa only [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_one,
    coe_nnnorm] using! (h.2.1 x u))

theorem DLSOuterField.sobolev (h : DLSOuterField ψ C) (hb : IsBounded (Ω : Set (Source m)))
    {p : ℝ≥0∞} (hf : MemMetricSobolev Ω p f) (t : ℝ) :
    MemMetricSobolev Ω p (dlsOuterVariation ψ t f) := by
  apply hf.map_of_growth (ψ := fun x u => u + t • ψ (x,u))
    (K := 1 + ‖t‖₊ * C) (C := ‖t‖₊ * C) hb
  · exact fun x => LipschitzWith.id.add ((lipschitzWith_smul t).comp (h.lipschitz_right x))
  intro u
  simpa only [zero_add,mul_assoc,Function.comp_def] using!
    (LipschitzWith.const u).add ((lipschitzWith_smul t).comp (h.lipschitz_left u))

theorem DLSOuterField.injective (h : DLSOuterField ψ C) (ht : |t| * C < 1)
    (x : Source m) : Function.Injective (fun u => u + t • ψ (x,u)) := by
  intro u v he
  by_contra huv
  have hsub : u - v = t • (ψ (x,v) - ψ (x,u)) := by
    rw [smul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))
  have hlt := mul_lt_mul_of_pos_right ht (dist_pos.mpr huv)
  have hd : dist u v ≤ |t| * C * dist u v := by
    have hdist : dist u v = |t| * dist (ψ (x,u)) (ψ (x,v)) := by
      rw [dist_eq_norm u v,hsub,norm_smul,Real.norm_eq_abs,
        dist_comm (ψ (x,u)),dist_eq_norm]
    rw [mul_assoc]
    exact hdist.trans_le (mul_le_mul_of_nonneg_left
      ((h.lipschitz_right x).dist_le_mul u v) (abs_nonneg _))
  linarith

private theorem variation_comp (h : DLSOuterField ψ C) (t : ℝ) (x : Source m)
    (u : Source n) (A : Source m →L[ℝ] Source n) :
    (ContinuousLinearMap.snd ℝ (Source m) (Source n) + t • fderiv ℝ ψ (x,u)).comp
      ((ContinuousLinearMap.id ℝ (Source m)).prod A) =
        A + t • dlsOuterDifferential ψ x u A := by
  have hd := (h.1.differentiable one_ne_zero (x,u)).hasFDerivAt
  have h₁ : fderiv ℝ (fun y => ψ (y,u)) x =
      (fderiv ℝ ψ (x,u)).comp (ContinuousLinearMap.inl ℝ _ _) :=
    (hd.comp x (hasFDerivAt_prodMk_left x u)).fderiv
  have h₂ : fderiv ℝ (fun v => ψ (x,v)) u =
      (fderiv ℝ ψ (x,u)).comp (ContinuousLinearMap.inr ℝ _ _) :=
    (hd.comp u (hasFDerivAt_prodMk_right x u)).fderiv
  unfold dlsOuterDifferential
  rw [h₁,h₂]
  apply ContinuousLinearMap.ext
  intro v
  change A v + t • (fderiv ℝ ψ (x,u) (v,A v)) =
    A v + t • (fderiv ℝ ψ (x,u) (v,0) + fderiv ℝ ψ (x,u) (0,A v))
  simp [← map_add]

/-- DLS (1.16) applies to these variations for all sufficiently small t.
No sheet collision can be created, even if the input already has collisions. -/
theorem DLSOuterField.approx (h : DLSOuterField ψ C) (ht : |t| * C < 1)
    {x : Source m} {b : Fin Q → Source n} {M : Fin Q → Source m →L[ℝ] Source n}
    (hd : HasApproxQFDerivAt f b M x) :
    HasApproxQFDerivAt (dlsOuterVariation ψ t f) (fun i => b i + t • ψ (x,b i))
      (fun i => M i + t • dlsOuterDifferential ψ x (b i) (M i)) x := by
  let Ψ (p : Source m × Source n) := p.2 + t • ψ p
  have hΨ (i : Fin Q) : HasFDerivAt Ψ
      (ContinuousLinearMap.snd ℝ _ _ + t • fderiv ℝ ψ (x,b i)) (x,b i) :=
    hasFDerivAt_snd.add (((h.1.differentiable one_ne_zero _).hasFDerivAt).const_smul t)
  have hh := hd.map_iff hΨ
  simp_rw [variation_comp h] at hh
  apply hh.mpr
  intro i j he
  have hbij : b i = b j := h.injective ht x he
  rw [hbij,(hasApproxQFDerivAt_iff.mp hd).2.1 i j hbij]

end LeanGeometry.QValued
