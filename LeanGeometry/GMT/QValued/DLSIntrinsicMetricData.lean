module

public import LeanGeometry.GMT.QValued.DLSIntrinsicMetricRow
public import LeanGeometry.GMT.QValued.DLSDenseGradient
import LeanGeometry.GMT.QValued.DistanceProbes

/-! # The metric of DLS on Sobolev Q-valued maps

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
§4.1.2, (4.3). We use a row for the scalar distances to a fixed dense
sequence and one row for each partial derivative. Subtracting the
distance from a base configuration makes the scalar distances order
bounded. This cancels out of all differences.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Topology Set
open scoped ENNReal
attribute [local instance] matchingMetric

/-- One row of values followed by the coordinate derivative rows. -/
abbrev DLSProbeData {m : ℕ} (Ω : Set (Source m)) (p : ℝ≥0∞) :=
  PiLp 1 (fun _ : Option (Fin m) => DLSProbeRow p (volume.restrict Ω))

variable {m Q : ℕ} {E : Type*} [NormedAddCommGroup E]
  {Ω : Set (Source m)} {p : ℝ≥0∞} {f g : Source m → Sym E Q}
  {T : ℕ → Sym E Q} {u v : DLSProbeData Ω p}

/-- An intrinsic data set represents a Sobolev map if its value row
consists of the centered distance probes and its other rows are the
distributional derivatives of the corresponding probes. -/
@[expose] def RepresentsDLSMap (T : ℕ → Sym E Q) (f : Source m → Sym E Q)
    (u : DLSProbeData Ω p) : Prop :=
  MemMetricSobolev Ω p f ∧
  (∀ i, ((u none).entry i : Source m → ℝ) =ᵐ[volume.restrict Ω]
    fun x => matchingDist (f x) (T i) - matchingDist (T 0) (T i)) ∧
  ∀ j i, IsWeakPartial Ω (fun x => matchingDist (f x) (T i)) ((u (some j)).entry i) j

/-- Sobolev maps modulo a.e. equality for the metric (4.3). On a bounded
open set and for a dense T, every map has a representative in this space
and the representatives coincide exactly for maps equal a.e. -/
abbrev DLSIntrinsicSobolev (Ω : Set (Source m)) (p : ℝ≥0∞) (T : ℕ → Sym E Q) :=
  {u : DLSProbeData Ω p // ∃ f, RepresentsDLSMap T f u}

/-- Transport the distributional identity across almost-everywhere equalities. -/
theorem IsWeakPartial.congr_ae {a b a' b' : Source m → ℝ} {j : Fin m}
    (h : IsWeakPartial Ω a b j) (ha : a =ᵐ[volume.restrict Ω] a')
    (hb : b =ᵐ[volume.restrict Ω] b') : IsWeakPartial Ω a' b' j := by
  intro φ hφ hc ht
  refine Eq.trans ?_ ((h φ hφ hc ht).trans (congrArg Neg.neg ?_))
  · apply integral_congr_ae
    filter_upwards [hb] with x hx using congrArg (· * φ x) hx.symm
  · apply integral_congr_ae
    filter_upwards [ha] with x hx using congrArg (· * _) hx

/-- Every Sobolev map has data in the product. -/
theorem MemMetricSobolev.exists_probeData (hbd : Bornology.IsBounded Ω)
    (hf : MemMetricSobolev Ω p f) (T : ℕ → Sym E Q) :
    ∃ u : DLSProbeData Ω p, RepresentsDLSMap T f u := by
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hbd.measure_lt_top.ne
  obtain ⟨b,hb⟩ := hf.2.2
  let a (i : ℕ) (x : Source m) := matchingDist (f x) (T i) - matchingDist (T 0) (T i)
  have ha (i : ℕ) : MemLp (a i) p (volume.restrict Ω) :=
    (hb.2 (T i)).1.sub (memLp_const _)
  let r : DLSProbeRow p (volume.restrict Ω) :=
    DLSProbeRow.ofBound ha (hb.2 (T 0)).1 (fun i => Eventually.of_forall fun x => by
      rw [← Real.dist_eq]
      exact dist_dist_dist_le_left (f x) (T 0) (T i))
  choose d hd hd' hdb using fun j i => (hb.2 (T i)).2 j
  let s (j : Fin m) := DLSProbeRow.ofBound (hd j) (hb.1 j).1 (hdb j)
  let u : DLSProbeData Ω p := WithLp.toLp 1 (fun j => Option.elim j r s)
  exact ⟨u,hf,fun i => (ha i).coeFn_toLp,fun j i =>
    (hd' j i).congr_ae EventuallyEq.rfl (hd j i).coeFn_toLp.symm⟩

/-- The supremum of the value differences equals the matching distance. -/
theorem RepresentsDLSMap.value_gap (hf : RepresentsDLSMap T f u)
    (hg : RepresentsDLSMap T g v) (hT : DenseRange T) :
    ((u none).gap (v none) : Source m → ℝ) =ᵐ[volume.restrict Ω]
      fun x => matchingDist (f x) (g x) := by
  filter_upwards [(u none).gap_ae (v none),(u none).entry_sub_le_ae (v none),
    ae_all_iff.mpr hf.2.1,ae_all_iff.mpr hg.2.1] with x hgap hsub hu hv
  have he (i : ℕ) : (u none).entry i x - (v none).entry i x =
      matchingDist (f x) (T i) - matchingDist (g x) (T i) := by
    rw [hu,hv,sub_sub_sub_cancel_right]
  refine le_antisymm (hgap.trans_le (ciSup_le fun i => ?_))
    ((matchingDist_le_iff_probes T hT _ _ _).mpr fun i => ?_)
  · rw [he,← Real.dist_eq]
    exact dist_dist_dist_le_left (f x) (g x) (T i)
  · rw [← he]
    exact hsub i

/-- Order boundedness gives the actual scalar partial derivatives by (0.2). -/
theorem RepresentsDLSMap.least (hf : RepresentsDLSMap T f u)
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hT : DenseRange T) :
    IsLeastSobolevBound Ω p f (fun j x => ⨆ i, |(u (some j)).entry i x|) :=
  hf.1.isLeastSobolevBound_iSup hΩ hbd hT (fun j i => ⟨Lp.memLp _,hf.2.2 j i⟩)

/-- The metric model identifies precisely the a.e. equality classes.
The choice of scalar derivative representatives does not affect it. -/
theorem RepresentsDLSMap.eq_iff (hf : RepresentsDLSMap T f u)
    (hg : RepresentsDLSMap T g v) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hT : DenseRange T) : u = v ↔ f =ᵐ[volume.restrict Ω] g := by
  constructor
  · rintro rfl
    filter_upwards [ae_all_iff.mpr hf.2.1,ae_all_iff.mpr hg.2.1] with x hx hy
    apply eq_of_matchingDist_zero
    refine le_antisymm ((matchingDist_le_iff_probes T hT _ _ _).mpr fun i => ?_)
      (dist_nonneg (x := f x) (y := g x))
    have he := sub_left_inj.mp ((hx i).symm.trans (hy i))
    simp [he]
  · intro he
    let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hbd.measure_lt_top.ne
    apply PiLp.ext
    intro j
    apply DLSProbeRow.ext
    funext i
    apply Lp.ext
    cases j with
    | none =>
      filter_upwards [hf.2.1 i,hg.2.1 i,he] with x hx hy h
      rw [hx,hy,h]
    | some j =>
      have he' := he.fun_comp fun S => matchingDist S (T i)
      exact ((hf.2.2 j i).congr_ae he' EventuallyEq.rfl).ae_eq hΩ (hg.2.2 j i)
        ((Lp.memLp _).integrable hf.1.1) ((Lp.memLp _).integrable hg.1.1)

variable [Fact (1 ≤ p)]

theorem dls_probeData_dist (u v : DLSProbeData Ω p) :
    dist u v = dist (u none) (v none) + ∑ j, dist (u (some j)) (v (some j)) := by
  rw [PiLp.dist_eq_sum (by simp),Fintype.sum_option]
  simp

/-- The distance inherited from the product is precisely (4.3), with
the pointwise supremum taken before the Lᵖ norm. -/
theorem RepresentsDLSMap.dist_eq (hf : RepresentsDLSMap T f u)
    (hg : RepresentsDLSMap T g v) (hT : DenseRange T) :
    dist u v = (eLpNorm (fun x => matchingDist (f x) (g x)) p (volume.restrict Ω)).toReal +
      ∑ j, (eLpNorm (fun x => ⨆ i, |(u (some j)).entry i x - (v (some j)).entry i x|)
        p (volume.restrict Ω)).toReal := by
  rw [dls_probeData_dist,DLSProbeRow.dist_eq,Lp.norm_def,eLpNorm_congr_ae (hf.value_gap hg hT)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [DLSProbeRow.dist_eq,Lp.norm_def,eLpNorm_congr_ae ((u (some j)).gap_ae (v (some j)))]

end LeanGeometry.QValued
