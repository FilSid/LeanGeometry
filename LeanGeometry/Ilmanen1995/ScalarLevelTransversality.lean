module

public import LeanGeometry.Ilmanen1995.RegularMaterialScalarLevel
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LeanGeometry.Ilmanen1995.ScalarSard
import LeanGeometry.Ilmanen1995.SliceLength
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.DiscreteSubset

/-! # Transversality of scalar cuts on fixed regular material levels -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ

/-- The critical values of a real-valued (C^1) function on an open
subset of the real line have zero length. -/
public theorem volume_image_critical_points_eq_zero_of_contDiffOn_real
    {U : Set ℝ} (hU : IsOpen U) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g U) :
    volume (g '' {x ∈ U | deriv g x = 0}) = 0 := by
  apply volume_image_eq_zero_of_critical_curve (γ := id) (fun _ _ ↦ differentiableAt_id)
  intro x hx
  have hd := (hg.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx.1)
  have h0 : fderiv ℝ g x = 0 := by
    rw [← toSpanSingleton_deriv, hx.2]
    ext
    simp
  exact h0 ▸ hd.hasFDerivAt

/-- For a fixed horizontal coordinate of a (C^1) plane function,
almost every value of its restriction to the vertical line is regular. -/
public theorem ae_vertical_fderiv_ne_zero_of_contDiffOn
    {U : Set Plane} (hU : IsOpen U) {g : Plane → ℝ} (hg : ContDiffOn ℝ 1 g U) (a : ℝ) :
    ∀ᵐ u : ℝ ∂volume, ∀ t : ℝ, (a,t) ∈ U → g (a,t) = u →
      fderiv ℝ g (a,t) (0,1) ≠ 0 := by
  let V := (fun t : ℝ ↦ (a,t)) ⁻¹' U
  let h (t : ℝ) := g (a,t)
  have hV : IsOpen V := hU.preimage (continuous_const.prodMk continuous_id)
  have hh : ContDiffOn ℝ 1 h V :=
    hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht ↦ ht)
  have hNull := volume_image_critical_points_eq_zero_of_contDiffOn_real hV hh
  have hAvoid : ∀ᵐ u : ℝ ∂volume, u ∉ h '' {t ∈ V | deriv h t = 0} := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hNull
  filter_upwards [hAvoid] with u hu t ht htu hZero
  apply hu
  refine ⟨t,⟨ht,?_⟩,htu⟩
  have hgAt := (hg.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds ht)
  exact (deriv_prod_fixed_fst g hgAt).trans hZero

section Material

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {f : M → ℝ}

namespace RegularMaterialScalarLevel

/-- In all actual product charts of one fixed regular material level,
almost every second scalar value cuts that level transversely. -/
public theorem ae_vertical_fderiv_ne_zero
    (L : RegularMaterialScalarLevel S f) (g : M → ℝ)
    (hg : ∀ i, ContDiffOn ℝ 1 (g ∘ L.inverse i) (L.charts i).target) :
    ∀ᵐ u : ℝ ∂volume, ∀ i t, (L.value,t) ∈ (L.charts i).target →
      g (L.inverse i (L.value,t)) = u →
      fderiv ℝ (g ∘ L.inverse i) (L.value,t) (0,1) ≠ 0 := by
  rw [ae_all_iff]
  exact fun i ↦ ae_vertical_fderiv_ne_zero_of_contDiffOn (L.charts i).open_target (hg i) L.value

/-- The physical squared distance is (C^1) in each induced product chart
of a fixed regular level. -/
public theorem contDiffOn_squaredRadius
    (L : RegularMaterialScalarLevel S f) (y : E) (i : ℕ) :
    ContDiffOn ℝ 1 (fun z ↦ ‖S.position (L.inverse i z) - y‖ ^ 2) (L.charts i).target :=
  (contDiff_norm_sq ℝ).comp_contDiffOn ((L.position_smooth i).sub contDiffOn_const)

/-- The actual squared distance to an arbitrary ambient center is
transverse on a fixed regular material level at almost every value. -/
public theorem ae_vertical_fderiv_radiusSq_ne_zero
    (L : RegularMaterialScalarLevel S f) (y : E) :
    ∀ᵐ u : ℝ ∂volume, ∀ i t, (L.value,t) ∈ (L.charts i).target →
      ‖S.position (L.inverse i (L.value,t)) - y‖ ^ 2 = u →
      fderiv ℝ (fun z ↦ ‖S.position (L.inverse i z) - y‖ ^ 2) (L.value,t) (0,1) ≠ 0 :=
  L.ae_vertical_fderiv_ne_zero (fun x ↦ ‖S.position x - y‖ ^ 2) (L.contDiffOn_squaredRadius y)

/-- A transverse intersection of a fixed regular material level with a
second scalar level is discrete in the material surface. -/
public theorem isDiscrete_inter_level_of_vertical_fderiv_ne_zero
    (L : RegularMaterialScalarLevel S f) (g : M → ℝ)
    (hg : ∀ i, ContDiffOn ℝ 1 (g ∘ L.inverse i) (L.charts i).target) {u : ℝ}
    (hReg : ∀ i t, (L.value,t) ∈ (L.charts i).target →
      g (L.inverse i (L.value,t)) = u →
      fderiv ℝ (g ∘ L.inverse i) (L.value,t) (0,1) ≠ 0) :
    IsDiscrete (f ⁻¹' {L.value} ∩ g ⁻¹' {u}) := by
  let Q := f ⁻¹' {L.value} ∩ g ⁻¹' {u}
  change IsDiscrete Q
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (L.full_regular_level hx.1)
  let a := L.charts i
  let t := (a x).2
  let H := g ∘ L.inverse i
  let h (s : ℝ) := H (L.value,s)
  have hFst (v : M) (hv : v ∈ Q) (ha : v ∈ a.source) : (a v).1 = L.value :=
    ((L.product_charts i).2.2 ha).trans hv.1
  have hPair (v : M) (hv : v ∈ Q) (ha : v ∈ a.source) : (L.value,(a v).2) = a v :=
    Prod.ext (hFst v hv ha).symm rfl
  have hAt (v : M) (hv : v ∈ Q) (ha : v ∈ a.source) : (L.value,(a v).2) ∈ a.target :=
    hPair v hv ha ▸ a.map_source ha
  have hInv (v : M) (hv : v ∈ Q) (ha : v ∈ a.source) : L.inverse i (L.value,(a v).2) = v := by
    rw [hPair v hv ha, (L.product_charts i).2.1 (a.map_source ha), a.left_inv ha]
  have h₁ : DifferentiableAt ℝ H (L.value,t) :=
    ((hg i).differentiableOn one_ne_zero).differentiableAt (a.open_target.mem_nhds (hAt x hx hi))
  have hAtValue : h t = u := by
    change g (L.inverse i (L.value,t)) = u
    rw [hInv x hx hi]
    exact hx.2
  have hLine : HasDerivAt (fun s : ℝ ↦ (L.value,s)) (0,1) t :=
    (hasDerivAt_const t L.value).prodMk (hasDerivAt_id t)
  have h₂ : DifferentiableAt ℝ h t := h₁.comp t hLine.differentiableAt
  have hDeriv : deriv h t ≠ 0 := by
    rw [show deriv h t = _ from deriv_prod_fixed_fst H h₁]
    exact hReg i t (hAt x hx hi) hAtValue
  have hNear : ∀ᶠ s in 𝓝[≠] t, h s ≠ u := h₂.hasDerivAt.eventually_ne hDeriv
  obtain ⟨ε,hε,hεSub⟩ := Metric.mem_nhdsWithin_iff.mp hNear
  let U := a.source ∩ a ⁻¹' (Prod.snd ⁻¹' Metric.ball t ε)
  have hU : IsOpen U := a.isOpen_inter_preimage (Metric.isOpen_ball.preimage continuous_snd)
  have hxU : x ∈ U := ⟨hi,Metric.mem_ball_self hε⟩
  refine ⟨U,hU,?_⟩
  ext v
  constructor
  · intro hv
    apply mem_singleton_iff.mpr
    by_contra hne
    have hs : (a v).2 ≠ t := by
      intro heq
      exact hne (a.injOn hv.1.1 hi (Prod.ext
        ((hFst v hv.2 hv.1.1).trans (hFst x hx hi).symm) heq))
    have hVal : h (a v).2 = u := by
      change g (L.inverse i (L.value,(a v).2)) = u
      rw [hInv v hv.2 hv.1.1]
      exact hv.2.2
    exact hεSub ⟨hv.1.2,hs⟩ hVal
  · rintro rfl
    exact ⟨hxU,hx⟩

/-- A physical sphere cuts a continuous regular material level in
finitely many material points whenever the actual vertical derivative
of squared distance is nonzero at every intersection. Distinct material
sheets at the same spatial point are counted separately. -/
public theorem finite_inter_sphere_of_vertical_fderiv_ne_zero
    [FiniteDimensional ℝ E] (L : RegularMaterialScalarLevel S f) (hf : Continuous f)
    (y : E) {r : ℝ} (hr : 0 ≤ r)
    (hReg : ∀ i t, (L.value,t) ∈ (L.charts i).target →
      ‖S.position (L.inverse i (L.value,t)) - y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (L.inverse i z) - y‖ ^ 2) (L.value,t) (0,1) ≠ 0) :
    (f ⁻¹' {L.value} ∩ S.position ⁻¹' Metric.sphere y r).Finite := by
  let Q := f ⁻¹' {L.value} ∩ S.position ⁻¹' Metric.sphere y r
  have hC : IsCompact Q := (S.proper.isCompact_preimage (isCompact_sphere y r)).inter_left
    (isClosed_singleton.preimage hf)
  have hEq : (fun x ↦ ‖S.position x - y‖ ^ 2) ⁻¹' {r ^ 2} =
      S.position ⁻¹' Metric.sphere y r := by
    ext x
    change ‖S.position x - y‖ ^ 2 = r ^ 2 ↔ dist (S.position x) y = r
    rw [dist_eq_norm, sq_eq_sq₀ (norm_nonneg _) hr]
  have hDisc : IsDiscrete Q := by
    change IsDiscrete (f ⁻¹' {L.value} ∩ S.position ⁻¹' Metric.sphere y r)
    rw [← hEq]
    exact L.isDiscrete_inter_level_of_vertical_fderiv_ne_zero (fun x ↦ ‖S.position x - y‖ ^ 2)
      (L.contDiffOn_squaredRadius y) hReg
  let _ : DiscreteTopology Q := isDiscrete_iff_discreteTopology.mp hDisc
  let _ : CompactSpace Q := isCompact_iff_compactSpace.mp hC
  let _ : Finite Q := finite_univ_iff.mp (isCompact_univ.finite_of_discrete : (univ : Set Q).Finite)
  exact Set.toFinite Q

end RegularMaterialScalarLevel

/-- For a countable family of regular material levels, one full-measure
set of squared radii is good simultaneously in every chart of every
level. In particular the same radius can be used for finitely many
selected Gauss levels. -/
public theorem ae_vertical_fderiv_radiusSq_ne_zero_family
    {ι : Type*} [Countable ι] {f : ι → M → ℝ}
    (L : ∀ i, RegularMaterialScalarLevel S (f i)) (y : E) :
    ∀ᵐ u : ℝ ∂volume, ∀ j i t, ((L j).value,t) ∈ ((L j).charts i).target →
      ‖S.position ((L j).inverse i ((L j).value,t)) - y‖ ^ 2 = u →
      fderiv ℝ (fun z ↦ ‖S.position ((L j).inverse i z) - y‖ ^ 2)
        ((L j).value,t) (0,1) ≠ 0 :=
  ae_all_iff.mpr fun j ↦ (L j).ae_vertical_fderiv_radiusSq_ne_zero y

/-- The simultaneous transversality also holds for almost every positive
physical radius, using the squared distance test in material charts. -/
public theorem ae_vertical_fderiv_at_pos_radius_ne_zero_family
    {ι : Type*} [Countable ι] {f : ι → M → ℝ}
    (L : ∀ i, RegularMaterialScalarLevel S (f i)) (y : E) :
    ∀ᵐ r : ℝ ∂volume, 0 < r → ∀ j i t, ((L j).value,t) ∈ ((L j).charts i).target →
      ‖S.position ((L j).inverse i ((L j).value,t)) - y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position ((L j).inverse i z) - y‖ ^ 2)
        ((L j).value,t) (0,1) ≠ 0 := by
  have h := ae_vertical_fderiv_radiusSq_ne_zero_family L y
  rw [ae_iff] at h ⊢
  refine measure_mono_null ?_ (volume_positive_sq_preimage_eq_zero h)
  intro r hr
  exact not_imp.mp hr

/-- Almost every positive sphere has a finite material intersection with
each member of a countable family of continuous regular levels. -/
public theorem ae_finite_inter_sphere_family
    [FiniteDimensional ℝ E] {ι : Type*} [Countable ι] {f : ι → M → ℝ}
    (L : ∀ i, RegularMaterialScalarLevel S (f i)) (hf : ∀ i, Continuous (f i)) (y : E) :
    ∀ᵐ r : ℝ ∂volume, 0 < r → ∀ j,
      ((f j) ⁻¹' {(L j).value} ∩ S.position ⁻¹' Metric.sphere y r).Finite := by
  filter_upwards [ae_vertical_fderiv_at_pos_radius_ne_zero_family L y] with r hr hr₀ j
  exact (L j).finite_inter_sphere_of_vertical_fderiv_ne_zero (hf j) y hr₀.le (hr hr₀ j)

end Material
end LeanGeometry.Ilmanen1995
