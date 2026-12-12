module

public import LeanGeometry.GMT.QValued.DLSIntrinsicMetricData
import LeanGeometry.GMT.QValued.DistanceProbes
import Mathlib.MeasureTheory.Function.Holder

/-! # Completeness of the intrinsic Sobolev metric

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
Proposition 4.3. A limit of probe data is represented by a Q-valued map:
the value row gives pointwise Cauchy subsequences in the matching metric,
and strong convergence of the derivative rows passes the weak identities
to the limit. The criterion by dense probes then yields Sobolev membership.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff
attribute [local instance] matchingMetric
local instance intrinsicMatchingBorel (Q : ℕ) (E : Type*) [NormedAddCommGroup E] :
    MeasurableSpace (Sym E Q) := borel _

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem tendsto_integral_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {z : ℕ → Lp ℝ p μ} {w : Lp ℝ p μ} (hz : Tendsto z atTop (𝓝 w))
    {φ : X → ℝ} (hφ : MemLp φ p.conjExponent μ) :
    Tendsto (fun n => ∫ x, z n x * φ x ∂μ) atTop (𝓝 (∫ x, w x * φ x ∂μ)) := by
  let : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  let B := ContinuousLinearMap.mul ℝ ℝ
  let L := (B.lpPairing μ p p.conjExponent).flip (hφ.toLp _)
  have he (u : Lp ℝ p μ) : L u = ∫ x, u x * φ x ∂μ := by
    refine (B.lpPairing_eq_integral u (hφ.toLp _)).trans (integral_congr_ae ?_)
    filter_upwards [hφ.coeFn_toLp] with x hx
    rw [hx]
    rfl
  simp_rw [← he]
  exact (L.continuous.tendsto _).comp hz

variable {m : ℕ} {Ω : Set (Source m)}

/-- The distributional partial derivative relation is closed under strong
Lᵖ convergence on both sides. This also covers the endpoint exponents. -/
theorem dls_weak_partial_closed_lp {a b : ℕ → Lp ℝ p (volume.restrict Ω)}
    {u v : Lp ℝ p (volume.restrict Ω)} {j : Fin m}
    (ha : Tendsto a atTop (𝓝 u)) (hb : Tendsto b atTop (𝓝 v))
    (hd : ∀ n, IsWeakPartial Ω (a n) (b n) j) : IsWeakPartial Ω u v j := by
  intro φ hφ hc hs
  let ψ := fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)
  have hψ : Continuous ψ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hk : HasCompactSupport ψ := (hc.fderiv ℝ).comp_left
    (g := fun L : Source m →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) rfl
  exact tendsto_nhds_unique_of_eventuallyEq
    (tendsto_integral_mul hb (hφ.continuous.memLp_of_hasCompactSupport hc))
    (tendsto_integral_mul ha (hψ.memLp_of_hasCompactSupport hk)).neg
    (Eventually.of_forall fun n => hd n φ hφ hc hs)

variable {E : Type*} [NormedAddCommGroup E] {Q : ℕ} {T : ℕ → Sym E Q}
  {F : ℕ → Source m → Sym E Q} {u : ℕ → DLSProbeData Ω p} {v : DLSProbeData Ω p}

private theorem value_limit [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hT : DenseRange T) (hu : ∀ n, RepresentsDLSMap T (F n) (u n))
    (hv : Tendsto u atTop (𝓝 v)) :
    ∃ f : Source m → Sym E Q, AEMeasurable f (volume.restrict Ω) ∧
      ∀ i, ((v none).entry i : Source m → ℝ) =ᵐ[volume.restrict Ω] fun x =>
        matchingDist (f x) (T i) - matchingDist (T 0) (T i) := by
  classical
  let : BorelSpace (Sym E Q) := ⟨rfl⟩
  let : ProperSpace (Sym E Q) := matching_properSpace
  have hval : Tendsto (fun n => u n none) atTop (𝓝 (v none)) :=
    ((PiLp.continuous_apply 1 _ none).tendsto _).comp hv
  let b n := (u n none).gap (v none)
  have ht : Tendsto b atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_iff_dist_tendsto_zero.mp hval
  obtain ⟨σ,_,hσ⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have ha : ∀ᵐ x ∂volume.restrict Ω,
      Tendsto (fun n => b (σ n) x) atTop (𝓝 0) ∧ ∀ n i,
        |(matchingDist (F (σ n) x) (T i) - matchingDist (T 0) (T i)) -
          (v none).entry i x| ≤ b (σ n) x := by
    filter_upwards [hσ,Lp.coeFn_zero ℝ p _,ae_all_iff.mpr fun n =>
      (u (σ n) none).entry_sub_le_ae (v none),ae_all_iff.mpr fun n =>
      ae_all_iff.mpr (hu (σ n)).2.1] with x hx hz hh he
    refine ⟨?_,fun n i => ?_⟩
    · rw [hz,Pi.zero_apply] at hx
      exact hx
    · rw [← he n i]
      exact hh n i
  have hex : ∀ᵐ x ∂volume.restrict Ω, ∃ y, Tendsto (fun n => F (σ n) x) atTop (𝓝 y) := by
    filter_upwards [ha] with x hx
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hx.1.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N,fun k hk l hl => lt_of_le_of_lt ?_
      (show b (σ k) x + b (σ l) x < ε by simpa using add_lt_add (hN k hk) (hN l hl))⟩
    apply (matchingDist_le_iff_probes T hT _ _ _).mpr
    intro i
    have h := abs_sub_le
      (matchingDist (F (σ k) x) (T i) - matchingDist (T 0) (T i))
      ((v none).entry i x) (matchingDist (F (σ l) x) (T i) - matchingDist (T 0) (T i))
    rw [sub_sub_sub_cancel_right,abs_sub_comm ((v none).entry i x)] at h
    exact h.trans (add_le_add (hx.2 k i) (hx.2 l i))
  let f (x : Source m) := if h : ∃ y, Tendsto (fun n => F (σ n) x) atTop (𝓝 y)
    then h.choose else T 0
  have hf : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => F (σ n) x) atTop (𝓝 (f x)) := by
    filter_upwards [hex] with x hx
    dsimp [f]
    rw [dite_eq_left hx]
    exact hx.choose_spec
  refine ⟨f,aemeasurable_of_tendsto_metrizable_ae' (fun n => (hu (σ n)).1.2.1) hf,?_⟩
  intro i
  filter_upwards [hf,ha] with x hx hy
  have ht' := ((hx.dist (tendsto_const_nhds (x := T i))).sub_const (matchingDist (T 0) (T i)))
  have hle := le_of_tendsto_of_tendsto'
    (ht'.sub_const ((v none).entry i x)).abs hy.1 (fun n => hy.2 n i)
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp hle)).symm

omit [Fact (1 ≤ p)] in
private theorem uncenter
    {f : Source m → Sym E Q} {i : ℕ}
    {w : Lp ℝ p (volume.restrict Ω)}
    (hw : (w : Source m → ℝ) =ᵐ[volume.restrict Ω] fun x =>
      matchingDist (f x) (T i) - matchingDist (T 0) (T i))
    {c : Lp ℝ p (volume.restrict Ω)}
    (hc : (c : Source m → ℝ) =ᵐ[volume.restrict Ω] fun _ => matchingDist (T 0) (T i)) :
    ((w + c : Lp ℝ p (volume.restrict Ω)) : Source m → ℝ) =ᵐ[volume.restrict Ω]
      fun x => matchingDist (f x) (T i) := by
  filter_upwards [Lp.coeFn_add w c,hw,hc] with x hx hy hz
  rw [hx,Pi.add_apply,hy,hz,sub_add_cancel]

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Sobolev data form a closed subset of the finite product of
complete rows. Density is used both to reconstruct a map and to extend
the common Lᵖ derivative bound to all configurations. -/
theorem dls_intrinsic_closed (hbd : Bornology.IsBounded Ω) (hT : DenseRange T) :
    IsClosed {w : DLSProbeData Ω p | ∃ f, RepresentsDLSMap T f w} := by
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hbd.measure_lt_top.ne
  apply IsSeqClosed.isClosed
  intro u v hu hv
  change ∀ n, ∃ f, RepresentsDLSMap T f (u n) at hu
  choose F hF using hu
  obtain ⟨f,hm,hf⟩ := value_limit hT hF hv
  have hl (j : Option (Fin m)) (i : ℕ) :
      Tendsto (fun n => (u n j).entry i) atTop (𝓝 ((v j).entry i)) :=
    ((DLSProbeRow.entry_lipschitz i).continuous.tendsto _).comp
      (((PiLp.continuous_apply 1 _ j).tendsto _).comp hv)
  let c (i : ℕ) := Lp.const p (volume.restrict Ω) (matchingDist (T 0) (T i))
  have hc (i : ℕ) : (c i : Source m → ℝ) =ᵐ[volume.restrict Ω]
      fun _ => matchingDist (T 0) (T i) := Lp.coeFn_const _ _ _
  have hd (j : Fin m) (i : ℕ) :
      IsWeakPartial Ω (fun x => matchingDist (f x) (T i)) ((v (some j)).entry i) j := by
    have h := dls_weak_partial_closed_lp ((hl none i).add_const (c i)) (hl (some j) i)
      (fun n => ((hF n).2.2 j i).congr_ae (uncenter ((hF n).2.1 i) (hc i)).symm
        EventuallyEq.rfl)
    exact h.congr_ae (uncenter (hf i) (hc i)) EventuallyEq.rfl
  refine ⟨f,⟨Fact.out,hm,fun j x => (v (some j)).envelope x,?_⟩,hf,hd⟩
  apply (dls_sobolev_bound_iff_dense hbd Fact.out hT).mpr
  refine ⟨fun j => ⟨Lp.memLp _,(Lp.coeFn_nonneg _).mpr (v (some j)).envelope_nonneg⟩,
    fun i => ⟨(Lp.memLp _).ae_eq (uncenter (hf i) (hc i)),fun j => ?_⟩⟩
  refine ⟨_,Lp.memLp _,hd j i,?_⟩
  filter_upwards [(Lp.coeFn_le _ _).mpr ((v (some j)).entry_le i),
    Lp.coeFn_abs ((v (some j)).entry i)] with x hx he using he.symm.trans_le hx

/-- Completeness in Proposition 4.3. A dense sequence is fixed once for
the entire metric space. -/
theorem dls_intrinsic_complete (hbd : Bornology.IsBounded Ω) (hT : DenseRange T) :
    CompleteSpace (DLSIntrinsicSobolev Ω p T) := by
  exact @IsClosed.completeSpace_coe (DLSProbeData Ω p) _ _ _ (dls_intrinsic_closed hbd hT)

end LeanGeometry.QValued
