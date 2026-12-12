module

public import LeanGeometry.GMT.QValued.DLSComplexVectorArc

/-! # Angular energy under a White embedding

A continuous Euclidean representative taking values almost everywhere
in the closed embedded image can be lifted on the entire cut circle.
Pointwise local isometry gives equality of the two angular energies.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal NNReal
attribute [local instance] matchingMetric

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "μ" => (volume.restrict 𝓘)

variable {n Q N : ℕ} {f : ℝ → Sym (Source n) Q} {h : ℝ → Source N}
    {ξ : Sym (Source n) Q → Source N} {C : ℝ}

private theorem loop_of_selection {u : ℝ → Fin Q → Source n}
    (hu : ∀ t, (List.ofFn (u t) : Multiset (Source n)) = (f t).val)
    (ha : ∀ i, AbsolutelyContinuousOnInterval (fun t => u t i) 0 𝓛)
    (hd : ∀ i, MemLp (deriv (fun t => u t i)) 2 μ) (hp : f 𝓛 = f 0) :
    IsCircleSobolev 2 f := by
  let B (i : Fin Q) (t : ℝ) := ‖deriv (fun x => u x i) t‖
  have him (i) : MemLp (B i) 2 μ := (hd i).norm
  have hi := memLp_finsetSum Finset.univ (fun i _ => him i)
  have hp' : (1:ℝ≥0∞) ≤ 2 := by norm_num
  refine IsCircleSelection.sobolev (u:=u)
    (isCircleSelection_of_integral hp' (fun t _ => hu t) hi ?_) hp' hp
  intro x hx y hy hxy i
  have int {g : ℝ → ℝ} (hg : MemLp g 2 μ) : IntervalIntegrable g volume x y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr
      (IntegrableOn.mono_set (hg.integrable hp') (Icc_subset_Icc hx.1 hy.2))
  have hs : uIcc x y ⊆ uIcc 0 𝓛 := by
    rw [uIcc_of_le (by positivity : 0 ≤ 𝓛)]
    exact uIcc_subset_Icc hx hy
  exact (dls_ac_dist_le_integral hxy ((ha i).mono hs) (int (him i))).trans
    (intervalIntegral.integral_mono_on hxy (int (him i)) (int hi)
      (fun z _ => Finset.single_le_sum (f := fun j => B j z)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)))

theorem dls_hasCircleEnergy_of_white (hC : 0 < C) (hi : Function.Injective ξ)
    (hinv : ∀ s t, dist s t ≤ C * dist (ξ s) (ξ t))
    (hloc : ∀ a, ∃ δ > (0:ℝ), ∀ t, dist a t < δ → dist (ξ a) (ξ t) = dist a t)
    (ha : AbsolutelyContinuousOnInterval h 0 𝓛) (hp : h 𝓛 = h 0)
    (hd : MemLp (deriv h) 2 μ) (he : EqOn (ξ ∘ f) h 𝓘) :
    HasCircleEnergy f (∫ t in 𝓘, ‖deriv h t‖^2) := by
  have hL : 0 < 𝓛 := by positivity
  have hp' : (1:ℝ≥0∞) ≤ 2 := by norm_num
  have hper : f 𝓛 = f 0 := hi <|
    (he (right_mem_Icc.mpr hL.le)).trans (hp.trans (he (left_mem_Icc.mpr hL.le)).symm)
  have hb : ∀ x ∈ 𝓘, ∀ y ∈ 𝓘, x ≤ y →
      matchingDist (f x) (f y) ≤ ∫ t in x..y, C * ‖deriv h t‖ := by
    intro x hx y hy hxy
    have hs : uIcc x y ⊆ uIcc 0 𝓛 := by
      rw [uIcc_of_le hL.le]
      exact uIcc_subset_Icc hx hy
    have ht := (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr (hd.norm.integrable hp')
    rw [intervalIntegral.integral_const_mul]
    refine (hinv _ _).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [show ξ (f x) = h x from he hx,show ξ (f y) = h y from he hy]
    exact dls_ac_dist_le_integral hxy (ha.mono hs) (ht.mono_set hs)
  obtain ⟨u,hu,ha',hd',hv⟩ := sobolev_selection_of_integral_bound hL.le hp'
    (hd.norm.const_mul C) hb
  have hf := loop_of_selection hu ha' hd' hper
  have hE := hf.energy_of_selection (u:=u) (v:=fun t i => deriv (fun x => u x i) t)
    (fun t _ => hu t) (hv.mono fun _ h i => (h.1 i).hasDerivAt)
  refine Eq.mp (congrArg (HasCircleEnergy f) (integral_congr_ae ?_)) hE
  have hi' : ∀ᵐ t ∂μ, t ∈ Ioo 0 𝓛 := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hi',hv,ae_restrict_of_ae ha.boundedVariationOn.ae_differentiableAt_of_mem_uIcc]
    with t ht hv' hd''
  have hm : 𝓘 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨δ,hδ,hiso⟩ := hloc (f t)
  have hc := hf.2.1.continuousAt hm
  have hs : ‖deriv h t‖ = Real.sqrt (∑ i, ‖deriv (fun x => u x i) t‖^2) := by
    refine tendsto_nhds_unique (((hd'' ((uIcc_of_le hL.le).symm ▸ ht')).hasDerivAt.tendsto_slope.norm).congr'
      ?_) hv'.2.2.2
    filter_upwards [mem_nhdsWithin_of_mem_nhds hm,
      mem_nhdsWithin_of_mem_nhds (hc (ball_mem_nhds _ hδ))] with y hy hd
    have hdist := hiso (f y) ((dist_comm ..).trans_lt (mem_ball.mp hd))
    rw [dist_comm,dist_comm (f t),show ξ (f t) = h t from he ht',show ξ (f y) = h y from he hy] at hdist
    change ‖slope h t y‖ = dist (f y) (f t) / |y-t|
    rw [← hdist,dist_eq_norm,slope_def_module,norm_smul]
    simp [div_eq_inv_mul,Real.norm_eq_abs]
  rw [hs,Real.sq_sqrt (by positivity)]

/-- Lift an a.e. representative in the embedded image, preserving the circle energy. -/
theorem dls_circle_lift_white (hC : 0 < C) (hi : Function.Injective ξ) (hξ : LipschitzWith 1 ξ)
    (hinv : ∀ s t, dist s t ≤ C * dist (ξ s) (ξ t))
    (hloc : ∀ a, ∃ δ > (0:ℝ), ∀ t, dist a t < δ → dist (ξ a) (ξ t) = dist a t)
    (ha : AbsolutelyContinuousOnInterval h 0 𝓛) (hp : h 𝓛 = h 0)
    (hd : MemLp (deriv h) 2 μ) (he : (ξ ∘ f) =ᵐ[μ] h) :
    ∃ g, g =ᵐ[μ] f ∧ HasCircleEnergy g (∫ t in 𝓘, ‖deriv h t‖^2) := by
  let : ProperSpace (Sym (Source n) Q) := matching_properSpace
  let : Nonempty (Sym (Source n) Q) := ⟨Sym.replicate Q 0⟩
  have hL : 0 < 𝓛 := by positivity
  have hl : AntilipschitzWith ⟨C,hC.le⟩ ξ := AntilipschitzWith.of_le_mul_dist hinv
  have hclosed := hl.isClosed_range hξ.uniformContinuous
  have hc := ha.continuousOn
  rw [uIcc_of_le hL.le] at hc
  have he' : EqOn (fun t => infDist (h t) (range ξ)) (fun _ => 0) 𝓘 := by
    refine eqOn_Icc_of_continuousOn_ae_eq hL
      ((continuous_infDist_pt _).comp_continuousOn hc) continuousOn_const ?_
    filter_upwards [he] with t ht using infDist_zero_of_mem ⟨f t,ht⟩
  let g := Function.invFun ξ ∘ h
  have hg : EqOn (ξ ∘ g) h 𝓘 := fun _ ht =>
    Function.invFun_eq ((hclosed.mem_iff_infDist_zero (range_nonempty _)).mpr (he' ht))
  refine ⟨g,?_,dls_hasCircleEnergy_of_white hC hi hinv hloc ha hp hd hg⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,he] with t ht hv
  exact hi ((hg ht).trans hv.symm)

end LeanGeometry.QValued
