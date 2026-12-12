module

public import LeanGeometry.GMT.QValued.DLSCircleEnergy
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith

/-! # The angular part of the power map

DLS Lemma 3.12, p. 40, (3.25). Rolling an absolutely continuous loop
through the Q-th power map preserves Sobolev membership and divides its
intrinsic energy by Q.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Topology
open scoped ENNReal
attribute [local instance] matchingMetric

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))

variable {E : Type*} [NormedAddCommGroup E] {Q : ℕ} {h : ℝ → E} {p : ℝ≥0∞}

/-- Sum of all values of the angular map above the given angle. -/
@[expose] def rollCircle (Q : ℕ) (h : ℝ → E) (t : ℝ) : Sym E Q :=
  ⟨List.ofFn (fun i : Fin Q => h (dlsRootAngle i t)), by simp⟩

omit [NormedAddCommGroup E] in
theorem rollCircle_closed (hQ : 0 < Q) (he : h 𝓛 = h 0) :
    rollCircle Q h 𝓛 = rollCircle Q h 0 := by
  cases Q with
  | zero => omega
  | succ q =>
    let u (t : ℝ) (i : Fin (q+1)) := h (dlsRootAngle i t)
    have hu : u 𝓛 = u 0 ∘ finRotate (q+1) := by
      funext i
      apply isCyclicSelection_root he
      rw [coe_finRotate]
      split
      · subst i
        simp
      · exact .inl rfl
    apply Sym.ext
    change (List.ofFn (u 𝓛) : Multiset E) = List.ofFn (u 0)
    rw [hu]
    exact Multiset.coe_eq_coe.mpr ((finRotate (q+1)).ofFn_comp_perm _)

theorem dlsRootAngle_quasiMeasurePreserving (i : Fin Q) :
    QuasiMeasurePreserving (dlsRootAngle i) volume volume := by
  have hQ : (Q:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  have hm : QuasiMeasurePreserving (fun x : ℝ => x * (Q:ℝ)⁻¹) volume volume :=
    ⟨by fun_prop,by rw [Real.map_volume_mul_right (inv_ne_zero hQ)]
                    exact Measure.smul_absolutelyContinuous⟩
  unfold dlsRootAngle
  simpa only [Function.comp_def,div_eq_mul_inv] using
    hm.comp (measurePreserving_add_right volume (𝓛 * i.val)).quasiMeasurePreserving

theorem dlsRootAngle_memLp {g : ℝ → ℝ} (hg : MemLp g p (volume.restrict 𝓘)) (i : Fin Q) :
    MemLp (fun t => g (dlsRootAngle i t)) p (volume.restrict 𝓘) := by
  have hQ : (Q:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  have hm : MemLp ((𝓘).indicator g) p volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hg
  have hmul : MemLp ((𝓘).indicator g) p (volume.map (fun t : ℝ => t * (Q:ℝ)⁻¹)) := by
    rw [Real.map_volume_mul_right (inv_ne_zero hQ)]
    exact hm.smul_measure ENNReal.ofReal_ne_top
  have hsub := (hmul.comp_of_map (by fun_prop)).comp_measurePreserving
    (measurePreserving_add_right volume (𝓛 * i.val))
  refine (hsub.restrict 𝓘).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simp only [Function.comp_apply,← div_eq_mul_inv]
  exact indicator_of_mem (dlsRootAngle_mem i ht) _

private theorem root_integral (g : ℝ → ℝ) (i : Fin Q) (x y : ℝ) :
    (∫ t in x..y, g (dlsRootAngle i t)) =
      Q * ∫ t in dlsRootAngle i x..dlsRootAngle i y, g t := by
  have hQ : (Q:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  unfold dlsRootAngle
  rw [intervalIntegral.integral_comp_add_right (fun t => g (t / Q)),
    intervalIntegral.integral_comp_div _ hQ,smul_eq_mul]

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem root_ae_derivative (ha : AbsolutelyContinuousOnInterval h 0 𝓛) (i : Fin Q) :
    ∀ᵐ t ∂volume.restrict 𝓘, HasDerivAt (fun x => h (dlsRootAngle i x))
      ((1 / (Q:ℝ)) • deriv h (dlsRootAngle i t)) t := by
  have hd := (dlsRootAngle_quasiMeasurePreserving i).ae
    ha.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hd] with t ht hdt
  have hm : dlsRootAngle i t ∈ uIcc 0 𝓛 :=
    uIcc_of_le (by positivity : 0 ≤ 𝓛) ▸ dlsRootAngle_mem i ht
  exact (hdt hm).hasDerivAt.scomp t (((hasDerivAt_id' t).add_const (𝓛*i.val)).div_const Q)



/-- The boundary Sobolev assertion in Lemma 3.12, also valid with
exponent p in the full range from one to infinity. -/
theorem rollCircle_sobolev (hQ : 0 < Q) (hp : 1 ≤ p) (he : h 𝓛 = h 0)
    (ha : AbsolutelyContinuousOnInterval h 0 𝓛) (hd : MemLp (deriv h) p (volume.restrict 𝓘)) :
    IsCircleSobolev p (rollCircle Q h) := by
  have hL : 0 ≤ 𝓛 := by positivity
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  let B (i : Fin Q) (x : ℝ) := (Q:ℝ)⁻¹ * ‖deriv h (dlsRootAngle i x)‖
  have hB (i : Fin Q) : MemLp (B i) p (volume.restrict 𝓘) :=
    (dlsRootAngle_memLp hd.norm i).const_mul _
  have hi := memLp_finsetSum Finset.univ (fun i _ => hB i)
  refine IsCircleSelection.sobolev (u := fun t (i : Fin Q) => h (dlsRootAngle i t))
    (isCircleSelection_of_integral hp (fun _ _ => rfl) hi ?_) hp (rollCircle_closed hQ he)
  intro x hx y hy hxy i
  have int {g : ℝ → ℝ} (hg : MemLp g p (volume.restrict 𝓘)) : IntervalIntegrable g volume x y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr
      (IntegrableOn.mono_set (hg.integrable hp) (Icc_subset_Icc hx.1 hy.2))
  refine le_trans ?_ (intervalIntegral.integral_mono_on hxy (int (hB i)) (int hi)
    (fun z _ => Finset.single_le_sum (f := fun j => B j z)
      (fun j _ => by unfold B; positivity) (Finset.mem_univ i)))
  have hxy' := (dlsRootAngle_strictMono i).monotone hxy
  have hsub : uIcc (dlsRootAngle i x) (dlsRootAngle i y) ⊆ uIcc 0 𝓛 := by
    rw [uIcc_of_le hL,uIcc_of_le hxy']
    exact Icc_subset_Icc (dlsRootAngle_mem i hx).1 (dlsRootAngle_mem i hy).2
  have hI := (intervalIntegrable_iff_integrableOn_Icc_of_le hL).mpr (hd.norm.integrable hp)
  unfold B
  rw [intervalIntegral.integral_const_mul,root_integral (fun t => ‖deriv h t‖),
    inv_mul_cancel_left₀ hQ'.ne']
  exact dls_ac_dist_le_integral hxy' (ha.mono hsub) (hI.mono_set hsub)


/-- Change of variables under all angular branches. -/
theorem dlsRootAngle_integral_sum (hQ : 0 < Q) {g : ℝ → ℝ} (hg : IntegrableOn g 𝓘) :
    (∑ i : Fin Q, ∫ t in 𝓘, g (dlsRootAngle i t)) = Q * ∫ t in 𝓘, g t := by
  have hL : 0 ≤ 𝓛 := by positivity
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  let e (k : ℕ) := 𝓛 * k / (Q:ℝ)
  have hz : e 0 = 0 := by simp [e]
  have he : e Q = 𝓛 := mul_div_cancel_right₀ _ hQ'.ne'
  have he' (i : Fin Q) : e i.val = dlsRootAngle i 0 := by simp [e,dlsRootAngle]
  have he'' (i : Fin Q) : e (i.val+1) = dlsRootAngle i 𝓛 := by
    unfold e dlsRootAngle
    push_cast
    ring
  have hi (k : ℕ) (hk : k < Q) : IntervalIntegrable g volume (e k) (e (k+1)) := by
    let i : Fin Q := ⟨k,hk⟩
    rw [he' i,he'' i]
    apply ((intervalIntegrable_iff_integrableOn_Icc_of_le hL).mpr hg).mono_set
    rw [uIcc_of_le hL,uIcc_of_le ((dlsRootAngle_strictMono i).monotone hL)]
    exact Icc_subset_Icc (dlsRootAngle_mem i (left_mem_Icc.mpr hL)).1
      (dlsRootAngle_mem i (right_mem_Icc.mpr hL)).2
  calc
    _ = ∑ i : Fin Q, (Q:ℝ) * ∫ t in e i.val..e (i.val+1), g t := by
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hL,he' i,he'' i]
      exact root_integral g i 0 𝓛
    _ = _ := by
      rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun k => ∫ t in e k..e (k+1), g t),
        intervalIntegral.sum_integral_adjacent_intervals hi,hz,he,
        intervalIntegral.integral_of_le hL,integral_Icc_eq_integral_Ioc]

/-- DLS Lemma 3.12 (3.25). The angular energy of the rolled loop equals
the single-valued energy divided by Q. -/
theorem dls_lemma_3_12_boundary (hQ : 0 < Q) (he : h 𝓛 = h 0)
    (ha : AbsolutelyContinuousOnInterval h 0 𝓛) (hd : MemLp (deriv h) 2 (volume.restrict 𝓘)) :
    HasCircleEnergy (rollCircle Q h) ((1 / (Q:ℝ)) * ∫ t in 𝓘, ‖deriv h t‖^2) := by
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  let g (t : ℝ) := ‖deriv h t‖ ^ 2
  have hg : IntegrableOn g 𝓘 :=
    (show MemLp (deriv h) ((2:ℕ) : ℝ≥0∞) (volume.restrict 𝓘) by simpa using hd).integrable_norm_pow
      (by decide)
  have hi (i : Fin Q) : IntegrableOn (fun t => g (dlsRootAngle i t)) 𝓘 := by
    have h' := dlsRootAngle_memLp hd.norm i
    have h'' := (show MemLp (fun t => ‖deriv h (dlsRootAngle i t)‖) ((2:ℕ) : ℝ≥0∞)
      (volume.restrict 𝓘) by simpa using h').integrable_norm_pow (by decide)
    simpa [IntegrableOn,g,Real.norm_eq_abs] using h''
  have hs := rollCircle_sobolev hQ (by norm_num) he ha hd
  have hv := ae_all_iff.mpr (root_ae_derivative ha (Q := Q))
  have henergy := hs.energy_of_selection (u := fun t i => h (dlsRootAngle i t))
    (v := fun t i => (1 / (Q:ℝ)) • deriv h (dlsRootAngle i t)) (fun _ _ => rfl) hv
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1 / (Q:ℝ)),
    mul_pow,← Finset.mul_sum] at henergy
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i),
    dlsRootAngle_integral_sum hQ hg,← mul_assoc,
    show (1/(Q:ℝ))^2 * Q = 1/Q by field_simp] at henergy
  exact henergy



/-- The energy identity in the notation of the parametrizations of
Proposition 1.5. -/
theorem IsCircleCover.energy {f : ℝ → Sym E Q} (hh : IsCircleCover 2 f h) (hQ : 0 < Q) :
    HasCircleEnergy f ((1 / (Q:ℝ)) * ∫ t in 𝓘, ‖deriv h t‖^2) := by
  obtain ⟨hp,he,_,ha,_,hd,hval⟩ := hh
  obtain ⟨hs,B,hB,hint⟩ := dls_lemma_3_12_boundary hQ he ha hd
  have hL : 0 ≤ 𝓛 := by positivity
  have hEq : EqOn (rollCircle Q h) f 𝓘 := fun t ht => Sym.ext (hval t ht)
  obtain ⟨u,hu,hctrl⟩ := hs.selection
  have hsel : IsCircleSelection 2 f u :=
    ⟨fun t ht => (hu t ht).trans (congrArg Subtype.val (hEq ht)),hctrl⟩
  have he' : f 𝓛 = f 0 := by
    rw [← hEq (right_mem_Icc.mpr hL),← hEq (left_mem_Icc.mpr hL),hs.2.2.1]
  have hf := hsel.sobolev hp he'
  have h₁ := hf.energy_of_selection (u := fun t i => h (dlsRootAngle i t))
    (v := fun t i => (1 / (Q:ℝ)) • deriv h (dlsRootAngle i t)) hval (ae_all_iff.mpr (root_ae_derivative ha))
  have h₂ := hs.energy_of_selection (u := fun t i => h (dlsRootAngle i t))
    (v := fun t i => (1 / (Q:ℝ)) • deriv h (dlsRootAngle i t)) (fun _ _ => rfl)
    (ae_all_iff.mpr (root_ae_derivative ha))
  rw [← h₂.unique ⟨hs,B,hB,hint⟩]
  exact h₁

end LeanGeometry.QValued
