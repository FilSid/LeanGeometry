module

public import LeanGeometry.GMT.QValued.IntrinsicEnergy
import LeanGeometry.GMT.QValued.DLSDenseGradientLimit

/-! # Dense families of distance probes

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
Proposition 4.2, p. 56, and (0.2), p. 3. The same Lᵖ majorants work
for all probes as soon as they work for a dense sequence. This gives
the pointwise countable supremum formula for any choice of derivative
representatives. Null sets may depend on the dense sequence.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Topology Set
open scoped ENNReal
attribute [local instance] matchingMetric

variable {m Q : ℕ} {E : Type*} [NormedAddCommGroup E]
  {Ω : Set (Source m)} {p : ℝ≥0∞} {f : Source m → Sym E Q}
  {b : Fin m → Source m → ℝ} {T : ℕ → Sym E Q}

/-- In Definition 0.5 one may use a dense sequence of configurations
without changing the admissible Lᵖ majorants or their values. -/
theorem dls_sobolev_bound_iff_dense (hbd : Bornology.IsBounded Ω) (hp : 1 ≤ p)
    (hT : DenseRange T) :
    IsSobolevBound Ω p f b ↔
      (∀ j, MemLp (b j) p (volume.restrict Ω) ∧ 0 ≤ᵐ[volume.restrict Ω] b j) ∧
      ∀ k, MemLp (fun x => matchingDist (f x) (T k)) p (volume.restrict Ω) ∧
        ∀ j, ∃ g : Source m → ℝ, MemLp g p (volume.restrict Ω) ∧
          IsWeakPartial Ω (fun x => matchingDist (f x) (T k)) g j ∧
          ∀ᵐ x ∂volume.restrict Ω, |g x| ≤ b j x := by
  refine ⟨fun hb => ⟨hb.1,fun k => hb.2 (T k)⟩,?_⟩
  rintro ⟨hb,ht⟩
  refine ⟨hb,fun S => ?_⟩
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hbd.measure_lt_top.ne
  obtain ⟨s,hs,hlim⟩ := mem_closure_iff_seq_limit.mp (hT S)
  choose k hk using hs
  have hs' : Tendsto (fun i => T (k i)) atTop (𝓝 S) :=
    hlim.congr' (Eventually.of_forall fun i => (hk i).symm)
  obtain ⟨C,hC⟩ := (tendsto_const_nhds.dist hs' (a := T 0)).bddAbove_range
  let u (i : ℕ) (x : Source m) := matchingDist (f x) (T (k i))
  let v (x : Source m) := matchingDist (f x) S
  let B (x : Source m) := matchingDist (f x) (T 0) + C
  have hB : MemLp B p (volume.restrict Ω) := (ht 0).1.add (memLp_const C)
  have hu (i : ℕ) : MemLp (u i) p (volume.restrict Ω) := (ht (k i)).1
  have hub (i : ℕ) (x : Source m) : |u i x| ≤ B x := by
    have hnn : 0 ≤ u i x := dist_nonneg (x := f x) (y := T (k i))
    rw [abs_of_nonneg hnn]
    exact (matchingDist_triangle (f x) (T 0) (T (k i))).trans
      (add_le_add le_rfl (hC (mem_range_self i)))
  have huv (x : Source m) : Tendsto (fun i => u i x) atTop (𝓝 (v x)) :=
    (tendsto_const_nhds (x := f x)).dist hs'
  refine ⟨hB.mono' (aestronglyMeasurable_of_tendsto_ae atTop
    (fun i => (hu i).aestronglyMeasurable) (Eventually.of_forall huv)) ?_,fun j => ?_⟩
  · filter_upwards with x
    rw [Real.norm_eq_abs]
    exact le_of_tendsto' (huv x).abs (fun i => hub i x)
  · exact dls_dominated_weak_partial_of_bound hbd hp (hb j).1
      (fun i => (ht (k i)).2 j) hu (hB.integrable hp)
      (fun i => Eventually.of_forall (hub i)) (Eventually.of_forall huv)

variable {g : Fin m → ℕ → Source m → ℝ}

private theorem bound_probe_derivatives (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hp : 1 ≤ p) (hb : IsSobolevBound Ω p f b)
    (hg : ∀ j k, MemLp (g j k) p (volume.restrict Ω) ∧
      IsWeakPartial Ω (fun x => matchingDist (f x) (T k)) (g j k) j) (j : Fin m) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ k, |g j k x| ≤ b j x := by
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hbd.measure_lt_top.ne
  apply ae_all_iff.mpr
  intro k
  obtain ⟨v,hv,hv',hvb⟩ := (hb.2 (T k)).2 j
  have he := (hg j k).2.ae_eq hΩ hv' ((hg j k).1.integrable hp) (hv.integrable hp)
  filter_upwards [he,hvb] with x hx hx' using (congrArg abs hx).trans_le hx'

/-- Formula (0.2) is itself a construction of the least Sobolev bound.
Any weak derivatives of the countably many probes can be used. -/
theorem MemMetricSobolev.isLeastSobolevBound_iSup (hΩ : IsOpen Ω)
    (hbd : Bornology.IsBounded Ω) (hf : MemMetricSobolev Ω p f) (hT : DenseRange T)
    (hg : ∀ j k, MemLp (g j k) p (volume.restrict Ω) ∧
      IsWeakPartial Ω (fun x => matchingDist (f x) (T k)) (g j k) j) :
    IsLeastSobolevBound Ω p f (fun j x => ⨆ k, |g j k x|) := by
  obtain ⟨hp,_,b,hb⟩ := hf
  have hdom := bound_probe_derivatives hΩ hbd hp hb hg
  have hsup (j : Fin m) : ∀ᵐ x ∂volume.restrict Ω, ∀ k, |g j k x| ≤ ⨆ l, |g j l x| := by
    filter_upwards [hdom j] with x hx
    exact fun k => le_ciSup ⟨b j x,forall_mem_range.mpr hx⟩ k
  refine ⟨(dls_sobolev_bound_iff_dense hbd hp hT).mpr ⟨fun j => ?_,fun k => ?_⟩,?_⟩
  · have hn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ ⨆ k, |g j k x| :=
      (hsup j).mono fun x hx => (abs_nonneg _).trans (hx 0)
    refine ⟨(hb.1 j).1.mono' ?_ ?_,hn⟩
    · exact (AEMeasurable.iSup (fun k =>
        (hg j k).1.abs.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    · filter_upwards [hn,hdom j] with x hx hx'
      rw [Real.norm_of_nonneg hx]
      exact ciSup_le hx'
  · exact ⟨(hb.2 (T k)).1,fun j =>
      ⟨g j k,(hg j k).1,(hg j k).2,(hsup j).mono fun _ hx => hx k⟩⟩
  · intro c hc j
    filter_upwards [bound_probe_derivatives hΩ hbd hp hc hg j] with x hx using ciSup_le hx

/-- DLS Proposition 4.2, including representation (0.2). One and the same
least bound works for *every* dense sequence and *every* choice of Lᵖ
representatives of the scalar derivatives. Existence for each probe is
part of the Sobolev bound. -/
theorem dls_proposition_4_2 (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hf : MemMetricSobolev Ω p f) :
    ∃ b, IsLeastSobolevBound Ω p f b ∧
      (∀ c, IsLeastSobolevBound Ω p f c → ∀ j, b j =ᵐ[volume.restrict Ω] c j) ∧
      ∀ T : ℕ → Sym E Q, DenseRange T → ∀ g : Fin m → ℕ → Source m → ℝ,
        (∀ j k, MemLp (g j k) p (volume.restrict Ω) ∧
          IsWeakPartial Ω (fun x => matchingDist (f x) (T k)) (g j k) j) →
        ∀ j, b j =ᵐ[volume.restrict Ω] (fun x => ⨆ k, |g j k x|) := by
  obtain ⟨b,hb⟩ := hf.exists_least_bound hΩ hbd
  exact ⟨b,hb,fun _ hc => hb.ae_eq hc,fun _ hT _ hg =>
    hb.ae_eq (hf.isLeastSobolevBound_iSup hΩ hbd hT hg)⟩

end LeanGeometry.QValued
