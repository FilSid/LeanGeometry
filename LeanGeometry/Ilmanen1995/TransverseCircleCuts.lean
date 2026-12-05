module

public import LeanGeometry.Ilmanen1995.ScalarSard
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.DiscreteSubset

/-! # Transverse coordinate-circle cuts

A circle can be chosen in an open radius interval to cross each prescribed
curve transversely, avoiding prescribed radii. Each intersection with a
compact portion of a curve is finite. These are local ingredients for
choosing the boundary circles of a surface disk cover. -/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

/-- An everywhere regular fiber of a differentiable real function on a compact
parameter set is finite. A nonzero derivative isolates each point of the
fiber, including points on the boundary of the parameter set. -/
public theorem finite_level_of_hasDerivAt_ne_zero_on_isCompact {K : Set ℝ}
    (hK : IsCompact K) {f f' : ℝ → ℝ} (hf : ContinuousOn f K) (v : ℝ)
    (hregular : ∀ t ∈ K, f t = v → HasDerivAt f (f' t) t ∧ f' t ≠ 0) :
    {t ∈ K | f t = v}.Finite := by
  let S : Set ℝ := {t ∈ K | f t = v}
  have hS : IsCompact S := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hclosed : IsClosed ((f ∘ Subtype.val : K → ℝ) ⁻¹' {v}) :=
      isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hf)
    convert hclosed.isCompact.image continuous_subtype_val using 1
    ext t
    constructor
    · rintro ⟨ht, htv⟩
      exact ⟨⟨t, ht⟩, htv, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t.property, ht⟩
  refine hS.finite (isDiscrete_iff_nhdsNE.mpr fun t ht ↦ ?_)
  obtain ⟨hd, hne⟩ := hregular t ht.1 ht.2
  have hSlope := (hd.tendsto_slope.mono_left inf_le_left :
    Tendsto (slope f t) (𝓝[≠] t ⊓ 𝓟 S) (𝓝 (f' t)))
  have hnonzero : ∀ᶠ x in 𝓝[≠] t ⊓ 𝓟 S, slope f t x ≠ 0 :=
    hSlope.eventually (isOpen_ne.mem_nhds hne)
  have hin : ∀ᶠ x in 𝓝[≠] t ⊓ 𝓟 S, x ∈ S :=
    (eventually_principal.mpr fun _ h ↦ h).filter_mono inf_le_right
  apply eventually_false_iff_eq_bot.mp
  filter_upwards [hnonzero, hin] with x hx hxS
  exact hx (by simp [slope_def_module, show f x = v from hxS.2, show f t = v from ht.2])

private theorem volume_image_critical_parameters_eq_zero {f : ℝ → ℝ} {K : Set ℝ}
    (hf : ∀ t ∈ K, DifferentiableAt ℝ f t) :
    volume (f '' {t ∈ K | deriv f t = 0}) = 0 := by
  have h := volume_image_eq_zero_of_critical_curve (f := f) (γ := id)
    (s := {t ∈ K | deriv f t = 0}) (fun _ _ ↦ differentiableAt_id)
    (fun t ht ↦ by
      have hd : HasDerivAt f 0 t := (ht.2 ▸ (hf t ht.1).hasDerivAt)
      simpa using hd.hasFDerivAt)
  simpa only [Function.comp_id] using h

/-- In any positive radius interval, one circle is simultaneously transverse
to a countable family of curves on compact parameter sets. The radius can
avoid a prescribed finite set. Transversality is the nonvanishing radial
component of the actual curve derivative. -/
public theorem exists_transverse_radius_for_compact_curves {ι E : Type*} [Countable ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ι → Set ℝ) (hK : ∀ i, IsCompact (K i)) (γ : ι → ℝ → E)
    (hγ : ∀ i, ∀ t ∈ K i, DifferentiableAt ℝ (γ i) t)
    (c : E) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {bad : Set ℝ} (hbad : bad.Finite) :
    ∃ r ∈ Ioo a b, r ∉ bad ∧
      (∀ i, ∀ t ∈ K i, γ i t ∈ Metric.sphere c r →
        ⟪γ i t - c, deriv (γ i) t⟫_ℝ ≠ 0) ∧
      ∀ i, (γ i '' K i ∩ Metric.sphere c r).Finite := by
  let f (i : ι) (t : ℝ) := ‖γ i t - c‖ ^ 2
  have hderiv (i : ι) (t : ℝ) (ht : t ∈ K i) :
      HasDerivAt (f i) (2 * ⟪γ i t - c, deriv (γ i) t⟫_ℝ) t :=
    ((hγ i t ht).hasDerivAt.sub_const c).norm_sq
  have hf (i : ι) : ∀ t ∈ K i, DifferentiableAt ℝ (f i) t :=
    fun t ht ↦ (hderiv i t ht).differentiableAt
  let B := ⋃ i, f i '' {t ∈ K i | deriv (f i) t = 0}
  have hB : volume B = 0 := measure_iUnion_null fun i ↦
    volume_image_critical_parameters_eq_zero (hf i)
  let D := bad ∪ {r : ℝ | 0 < r ∧ r ^ 2 ∈ B}
  have hD : volume D = 0 := measure_union_null_iff.mpr
    ⟨hbad.measure_zero volume, volume_positive_sq_preimage_eq_zero hB⟩
  have hnot : ¬ Ioo a b ⊆ D := by
    intro h
    have hz := measure_mono_null h hD
    rw [Real.volume_Ioo] at hz
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hz
  obtain ⟨r, hr, hrD⟩ := not_subset.mp hnot
  have hrpos := ha.trans_lt hr.1
  have hreg (i : ι) (t : ℝ) (ht : t ∈ K i) (hv : f i t = r ^ 2) :
      deriv (f i) t ≠ 0 := by
    intro hzero
    exact hrD (Or.inr ⟨hrpos, mem_iUnion.mpr ⟨i, t, ⟨ht, hzero⟩, hv⟩⟩)
  have hval (i : ι) (t : ℝ) (ht : γ i t ∈ Metric.sphere c r) : f i t = r ^ 2 := by
    rw [Metric.mem_sphere, dist_eq_norm] at ht
    simp only [f, ht]
  refine ⟨r, hr, fun h ↦ hrD (Or.inl h), ?_, ?_⟩
  · intro i t ht hcircle hzero
    apply hreg i t ht (hval i t hcircle)
    rw [(hderiv i t ht).deriv, hzero, mul_zero]
  · intro i
    have hfin := finite_level_of_hasDerivAt_ne_zero_on_isCompact (hK i)
      (f := f i) (f' := deriv (f i)) (fun t ht ↦ (hf i t ht).continuousAt.continuousWithinAt)
      (r ^ 2) fun t ht hv ↦ ⟨(hf i t ht).hasDerivAt, hreg i t ht hv⟩
    refine (hfin.image (γ i)).subset ?_
    rintro x ⟨⟨t, ht, rfl⟩, hcircle⟩
    exact ⟨t, ⟨ht, hval i t hcircle⟩, rfl⟩

/-- For finitely many compact curve pieces the entire intersection with the
chosen circle is finite, and any finite set of points can be avoided. -/
public theorem exists_transverse_circle_avoiding_finite_points {ι E : Type*} [Finite ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ι → Set ℝ) (hK : ∀ i, IsCompact (K i)) (γ : ι → ℝ → E)
    (hγ : ∀ i, ∀ t ∈ K i, DifferentiableAt ℝ (γ i) t)
    (c : E) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {P : Set E} (hP : P.Finite) :
    ∃ r ∈ Ioo a b, Disjoint (Metric.sphere c r) P ∧
      (∀ i, ∀ t ∈ K i, γ i t ∈ Metric.sphere c r →
        ⟪γ i t - c, deriv (γ i) t⟫_ℝ ≠ 0) ∧
      ((⋃ i, γ i '' K i) ∩ Metric.sphere c r).Finite := by
  obtain ⟨r, hr, havoid, htransverse, hfinite⟩ :=
    exists_transverse_radius_for_compact_curves K hK γ hγ c ha hab (hP.image (fun x ↦ dist x c))
  refine ⟨r, hr, disjoint_left.mpr ?_, htransverse, ?_⟩
  · intro x hx hxP
    exact havoid ⟨x, hxP, Metric.mem_sphere.mp hx⟩
  · rw [iUnion_inter]
    exact finite_iUnion hfinite

/-- A compact set covered by coordinate charts has a finite cover by
coordinate balls with room to change every radius. Enlarging a radius
within its interval keeps the original cover and the closed ball inside
the same coordinate chart. -/
public theorem exists_finite_coordinate_ball_cover_with_slack {M E : Type*}
    [TopologicalSpace M] [PseudoMetricSpace E] [ProperSpace E]
    {K : Set M} (hK : IsCompact K) (e : K → OpenPartialHomeomorph M E)
    (hsource : ∀ x : K, x.val ∈ (e x).source) :
    ∃ (A : Finset K) (r₀ r₁ : K → ℝ),
      (∀ x ∈ A, 0 < r₀ x ∧ r₀ x < r₁ x ∧
        Metric.closedBall (e x x.val) (r₁ x) ⊆ (e x).target) ∧
      ∀ r : K → ℝ, (∀ x ∈ A, r₀ x ≤ r x ∧ r x ≤ r₁ x) →
        K ⊆ (⋃ x ∈ A, (e x).symm '' Metric.ball (e x x.val) (r x)) ∧
          ∀ x ∈ A, IsCompact ((e x).symm '' Metric.closedBall (e x x.val) (r x)) := by
  classical
  have hball (x : K) : ∃ δ > 0, Metric.closedBall (e x x.val) δ ⊆ (e x).target := by
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp
      ((e x).open_target.mem_nhds ((e x).map_source (hsource x)))
    refine ⟨ε / 2, half_pos hε, ?_⟩
    exact (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεsub
  choose δ hδ hδsub using hball
  let V (x : K) := (e x).symm '' Metric.ball (e x x.val) (δ x / 2)
  have hVsub (x : K) : Metric.ball (e x x.val) (δ x / 2) ⊆ (e x).target :=
    (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (half_le_self (hδ x).le))).trans (hδsub x)
  have hV (x : K) : IsOpen (V x) :=
    (e x).isOpen_image_symm_of_subset_target Metric.isOpen_ball (hVsub x)
  have hcover : K ⊆ ⋃ x : K, V x := by
    intro x hx
    let k : K := ⟨x, hx⟩
    exact mem_iUnion.mpr ⟨k, e k x, Metric.mem_ball_self (half_pos (hδ k)),
      (e k).left_inv (hsource k)⟩
  obtain ⟨A, hA⟩ := hK.elim_finite_subcover V hV hcover
  refine ⟨A, (fun x ↦ δ x / 2), δ, (fun x _ ↦ ⟨half_pos (hδ x), half_lt_self (hδ x), hδsub x⟩),
    fun r hr ↦ ⟨?_, ?_⟩⟩
  · intro x hx
    obtain ⟨y, hxy⟩ := mem_iUnion.mp (hA hx)
    obtain ⟨hy, hxV⟩ := mem_iUnion.mp hxy
    exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy,
      image_mono (Metric.ball_subset_ball (hr y hy).1) hxV⟩⟩
  · intro x hx
    have hs : Metric.closedBall (e x x.val) (r x) ⊆ (e x).target :=
      (Metric.closedBall_subset_closedBall (hr x hx).2).trans (hδsub x)
    exact (isCompact_closedBall _ _).image_of_continuousOn ((e x).continuousOn_symm.mono hs)

/-- Select a coordinate ball in the material surface, even if the
previously drawn curves leave the chart. Before applying Sard their
parameter sets are restricted to the preimage of the outer compact disk.
The new material boundary misses the prescribed points and has finitely
many transverse intersections with the curves. -/
public theorem exists_material_coordinate_ball_with_transverse_boundary {ι M E : Type*}
    [Finite ι] [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (e : OpenPartialHomeomorph M E) (c : E) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hchart : Metric.closedBall c b ⊆ e.target)
    (K : ι → Set ℝ) (hK : ∀ i, IsCompact (K i)) (γ : ι → ℝ → M)
    (hγ : ∀ i, Continuous (γ i))
    (hdiff : ∀ i, ∀ t ∈ K i, γ i t ∈ e.source → DifferentiableAt ℝ (e ∘ γ i) t)
    {P : Set M} (hP : P.Finite) :
    ∃ r ∈ Ioo a b,
      IsOpen (e.symm '' Metric.ball c r) ∧ IsCompact (e.symm '' Metric.closedBall c r) ∧
      Disjoint (e.symm '' Metric.sphere c r) P ∧
      (∀ i, ∀ t ∈ K i, γ i t ∈ e.symm '' Metric.sphere c r →
        ⟪e (γ i t) - c, deriv (e ∘ γ i) t⟫_ℝ ≠ 0) ∧
      ((⋃ i, γ i '' K i) ∩ (e.symm '' Metric.sphere c r)).Finite := by
  let V := e.symm '' Metric.closedBall c b
  let W (i : ι) := K i ∩ (γ i) ⁻¹' V
  have hV : IsCompact V :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hchart)
  have hW (i : ι) : IsCompact (W i) :=
    (hK i).inter_right (hV.isClosed.preimage (hγ i))
  have hVsource : V ⊆ e.source := fun _ ⟨z, hz, hzx⟩ ↦ hzx ▸ e.map_target (hchart hz)
  obtain ⟨r, hr, hp, htrans, hfin⟩ := exists_transverse_circle_avoiding_finite_points
    W hW (fun i ↦ e ∘ γ i) (fun i t ht ↦ hdiff i t ht.1 (hVsource ht.2))
    c ha hab (hP.image e)
  have hbr : Metric.closedBall c r ⊆ Metric.closedBall c b :=
    Metric.closedBall_subset_closedBall hr.2.le
  have htarget : Metric.closedBall c r ⊆ e.target := hbr.trans hchart
  have hsphere : Metric.sphere c r ⊆ Metric.closedBall c r := Metric.sphere_subset_closedBall
  have hcut_sub : e.symm '' Metric.sphere c r ⊆ V := image_mono (hsphere.trans hbr)
  have hcut (x : M) (hx : x ∈ e.symm '' Metric.sphere c r) : e x ∈ Metric.sphere c r := by
    obtain ⟨z, hz, rfl⟩ := hx
    rwa [e.right_inv (htarget (hsphere hz))]
  refine ⟨r, hr,
    e.isOpen_image_symm_of_subset_target Metric.isOpen_ball (Metric.ball_subset_closedBall.trans htarget),
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono htarget),
    disjoint_left.mpr ?_, ?_, ?_⟩
  · intro x hx hxP
    exact disjoint_left.mp hp (hcut x hx) ⟨x, hxP, rfl⟩
  · intro i t ht htcut
    exact htrans i t ⟨ht, hcut_sub htcut⟩ (hcut (γ i t) htcut)
  · refine (hfin.image e.symm).subset ?_
    rintro x ⟨hx, hcutx⟩
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hx
    refine ⟨e (γ i t), ⟨?_, hcut (γ i t) hcutx⟩, e.left_inv (hVsource (hcut_sub hcutx))⟩
    exact mem_iUnion.mpr ⟨i, t, ⟨ht, hcut_sub hcutx⟩, rfl⟩

/-- A positive coordinate ball with its closed ball inside the chart has
the corresponding closed material disk as its closure and the material
coordinate circle as its topological frontier. -/
public theorem closure_frontier_material_coordinate_ball {M E : Type*}
    [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (e : OpenPartialHomeomorph M E) (c : E) {r : ℝ} (hr : 0 < r)
    (hchart : Metric.closedBall c r ⊆ e.target) :
    closure (e.symm '' Metric.ball c r) = e.symm '' Metric.closedBall c r ∧
    frontier (e.symm '' Metric.ball c r) = e.symm '' Metric.sphere c r := by
  have hcompact : IsCompact (e.symm '' Metric.closedBall c r) :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hchart)
  have hclosure : closure (e.symm '' Metric.ball c r) = e.symm '' Metric.closedBall c r := by
    refine (closure_minimal (image_mono Metric.ball_subset_closedBall) hcompact.isClosed).antisymm ?_
    rw [← closure_ball c hr.ne']
    refine ContinuousOn.image_closure ?_
    rw [closure_ball c hr.ne']
    exact e.continuousOn_symm.mono hchart
  refine ⟨hclosure, ?_⟩
  have hopen : IsOpen (e.symm '' Metric.ball c r) :=
    e.isOpen_image_symm_of_subset_target Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hchart)
  rw [frontier, hclosure, hopen.interior_eq, ← (e.symm.injOn.mono hchart).image_sdiff_subset
    Metric.ball_subset_closedBall, Metric.closedBall_sdiff_ball]

end LeanGeometry.Ilmanen1995
