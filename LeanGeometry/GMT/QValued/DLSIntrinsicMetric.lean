module

public import LeanGeometry.GMT.QValued.DLSIntrinsicMetricClosed
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! # The derivative norm on the complete DLS Sobolev space

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
Proposition 4.3 and (4.4). Taking the Euclidean norm of the vector of
least derivative bounds gives a 1-Lipschitz map into scalar Lᵖ for
the metric (4.3). The construction works also for p = 1 and p = ∞.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Topology Set
open scoped ENNReal
attribute [local instance] matchingMetric

variable {m Q : ℕ} {E : Type*} [NormedAddCommGroup E]
  {Ω : Set (Source m)} {p : ℝ≥0∞} {f : Source m → Sym E Q}
  {T : ℕ → Sym E Q} {u : DLSProbeData Ω p}

private def partials (u : DLSProbeData Ω p) (x : Source m) : Source m :=
  WithLp.toLp 2 (fun j => (u (some j)).envelope x)

private theorem partials_memLp (u : DLSProbeData Ω p) :
    MemLp (partials u) p (volume.restrict Ω) :=
  MemLp.of_eval_piLp fun _ => Lp.memLp _

/-- The magnitude |Df| as a scalar Lᵖ class. -/
def dlsDerivativeSize (u : DLSProbeData Ω p) : Lp ℝ p (volume.restrict Ω) :=
  (partials_memLp u).norm.toLp _

/-- The Lᵖ class is represented by the Euclidean norm of any choice
of representatives of the least derivative bounds. -/
theorem RepresentsDLSMap.derivativeSize_eq (hf : RepresentsDLSMap T f u)
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hT : DenseRange T)
    {b : Fin m → Source m → ℝ} (hb : IsLeastSobolevBound Ω p f b) :
    (dlsDerivativeSize u : Source m → ℝ) =ᵐ[volume.restrict Ω]
      fun x => Real.sqrt (∑ j, (b j x) ^ 2) := by
  have he (j : Fin m) : ((u (some j)).envelope : Source m → ℝ) =ᵐ[volume.restrict Ω] b j :=
    (u (some j)).envelope_ae.trans ((hf.least hΩ hbd hT).ae_eq hb j)
  filter_upwards [(partials_memLp u).norm.coeFn_toLp,ae_all_iff.mpr he] with x hx h
  refine hx.trans ?_
  rw [EuclideanSpace.norm_eq]
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  intro j _
  change ‖(u (some j)).envelope x‖ ^ 2 = _
  rw [h,Real.norm_eq_abs,sq_abs]

private theorem norm_le_sum_coords (z : Source m) : ‖z‖ ≤ ∑ i, ‖z i‖ := by
  rw [EuclideanSpace.norm_eq]
  exact (Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg (fun _ _ => norm_nonneg _),
    Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)⟩)

variable [Fact (1 ≤ p)]

/-- Quantitative form of (4.4), valid throughout the ambient product. -/
theorem dls_derivativeSize_lipschitz :
    LipschitzWith 1 (dlsDerivativeSize (Ω := Ω) (p := p)) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  let g (j : Fin m) := (u (some j)).gap (v (some j))
  have hg (j : Fin m) : ∀ᵐ x ∂volume.restrict Ω,
      ‖(partials u x - partials v x) j‖ ≤ g j x := by
    let a := (u (some j)).envelope
    let b := (v (some j)).envelope
    filter_upwards [(Lp.coeFn_le _ _).mpr ((u (some j)).envelope_sub_le (v (some j))),
      Lp.coeFn_abs (a - b),Lp.coeFn_sub a b] with x hx ha hb
    change ‖a x - b x‖ ≤ _
    rw [Real.norm_eq_abs]
    rwa [ha,hb,Pi.sub_apply] at hx
  rw [NNReal.coe_one,one_mul,dls_probeData_dist,dist_eq_norm]
  refine le_trans ?_ (le_add_of_nonneg_left dist_nonneg)
  refine le_trans ?_ (norm_sum_le Finset.univ g)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (dlsDerivativeSize u) (dlsDerivativeSize v),
    (partials_memLp u).norm.coeFn_toLp,(partials_memLp v).norm.coeFn_toLp,
    Lp.coeFn_finsetSum Finset.univ g,ae_all_iff.mpr hg] with x hs hu hv he hh
  rw [hs,Pi.sub_apply,Real.norm_eq_abs,he,Finset.sum_apply,Real.norm_eq_abs]
  change |(partials_memLp u).norm.toLp _ x - (partials_memLp v).norm.toLp _ x| ≤ _
  rw [hu,hv]
  exact (abs_norm_sub_norm_le _ _).trans ((norm_le_sum_coords _).trans
    ((Finset.sum_le_sum fun i _ => hh i).trans (le_abs_self _)))

/-- DLS Proposition 4.3. For the a.e. classes represented by
`DLSIntrinsicSobolev` the metric of (4.3) is complete and convergence in
that metric implies strong Lᵖ convergence of |Df|. -/
theorem dls_proposition_4_3 [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hbd : Bornology.IsBounded Ω) (hT : DenseRange T) :
    CompleteSpace (DLSIntrinsicSobolev Ω p T) ∧
      ∀ (w : ℕ → DLSIntrinsicSobolev Ω p T) (z : DLSIntrinsicSobolev Ω p T),
        Tendsto w atTop (𝓝 z) →
        Tendsto (fun k => dlsDerivativeSize (w k).val) atTop (𝓝 (dlsDerivativeSize z.val)) :=
  ⟨dls_intrinsic_complete hbd hT,fun _ z hw =>
    (dls_derivativeSize_lipschitz.continuous.tendsto z.val).comp
      ((continuous_subtype_val.tendsto z).comp hw)⟩

end LeanGeometry.QValued
