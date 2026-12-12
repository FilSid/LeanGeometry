module

public import LeanGeometry.GMT.QValued.DLSProbeSobolev
import LeanGeometry.GMT.QValued.DLSScalarCalculus

/-! # Uniform Sobolev bounds for centered scalar distance probes

Subtracting the distance to a fixed base point P keeps the Lᵖ norm of
every scalar probe bounded by the Lᵖ distance to P. This gives the same
bound for all probes in the proof of DLS Proposition 2.11.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter TauCeti TopologicalSpace
open scoped ENNReal Topology
attribute [local instance] matchingMetric

variable {m Q : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- The expression used in the proof of DLS 4.6. When b consists of the
least partial bounds, this is the Sobolev distance to the constant P. -/
@[expose] def dlsSobolevSize (Ω : Set (Source m)) (p : ℝ≥0∞) (f : Source m → Sym E Q)
    (b : Fin m → Source m → ℝ) (P : Sym E Q) : ℝ :=
  (eLpNorm (fun x => matchingDist (f x) P) p (volume.restrict Ω)).toReal +
    ∑ j, (eLpNorm (b j) p (volume.restrict Ω)).toReal

variable {Ω : Opens (Source m)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : Source m → Sym E Q} {b : Fin m → Source m → ℝ}
local notation "μ" => volume.restrict (Ω : Set (Source m))

/-- The jet norm of each centered scalar probe is bounded by the same
Sobolev size. Both endpoints p = 1 and p = ∞ are included. -/
theorem IsSobolevBound.centered_probe (hb : IsSobolevBound Ω p f b)
    (hΩ : Bornology.IsBounded (Ω : Set (Source m))) (P T : Sym E Q) :
    ∃ w : W1p volume Ω p, (W1p.value w : Source m → ℝ) =ᵐ[μ]
        (fun x => matchingDist (f x) T - matchingDist P T) ∧
      ‖w‖ ≤ dlsSobolevSize Ω p f b P := by
  have hu : DLSScalarBound Ω p (fun x => matchingDist (f x) T - matchingDist P T) b := by
    have h := (show DLSScalarBound Ω p (fun x => matchingDist (f x) T) b from hb.2 T).affine
      Fact.out hΩ (-matchingDist P T) 1
    simpa only [abs_one,one_mul,sub_eq_add_neg,add_comm] using h
  choose g hg hd hle using hu.2
  obtain ⟨w,hw,hgrad⟩ := dls_w1p_of_weak_partials_all (Ω := Ω) hu.1 hg hd
  rw [W1p.valueL_apply] at hw
  refine ⟨w,hw,(W1p.norm_le_norm_value_add_norm_gradient w).trans (add_le_add ?_ ?_)⟩
  · rw [← (Lp.norm_toLp _ (hb.2 P).1)]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hw,(hb.2 P).1.coeFn_toLp] with x hx hv
    rw [hx,hv,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (abs_dist_sub_le (f x) P T).trans (le_abs_self _)
  · let B (j : Fin m) : Lp ℝ p μ := (hb.1 j).1.toLp _
    have hB : ∑ j, ‖B j‖ = ∑ j, (eLpNorm (b j) p μ).toReal := by
      exact Finset.sum_congr rfl fun j _ => Lp.norm_toLp _ (hb.1 j).1
    rw [← hB]
    apply le_trans _ (norm_sum_le Finset.univ B)
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ae_all_iff.mpr hgrad,ae_all_iff.mpr hle,Lp.coeFn_finsetSum Finset.univ B,
      ae_all_iff.mpr (fun j => (hb.1 j).1.coeFn_toLp)] with x hx hle' hs he
    rw [hs,Finset.sum_apply,Real.norm_eq_abs]
    apply le_trans _ (le_abs_self _)
    rw [EuclideanSpace.norm_eq]
    apply le_trans (Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg (fun _ _ => norm_nonneg _),
      Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)⟩)
    apply Finset.sum_le_sum
    intro j _
    change ‖W1p.gradient w x j‖ ≤ (hb.1 j).1.toLp _ x
    rw [he j,hx j,Real.norm_eq_abs]
    exact hle' j

end LeanGeometry.QValued
