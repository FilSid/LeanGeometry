module

public import TauCeti.Analysis.Convex.LocalToGlobal
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Convexity charts of the linear torus moment model

The squared moduli map has continuous sections through every point over
the nonnegative orthant, and its fibers are images of tori. The linear
map given by the weights need not be open on the ambient vector space.
We prove relative openness by moving a little toward each possible lift
in a compact set, then translating nearby lifts of the target.
-/

public section

namespace LeanGeometry

open Filter Metric Set Topology

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a nonnegative point, a linear map sends relative neighborhoods
in the orthant to neighborhoods relative to the image of any compact
subset of the orthant. No rank condition on the map is required. -/
theorem image_mem_nhdsWithin_linearMap_nonneg (L : (ι → ℝ) →L[ℝ] E)
    {K : Set (ι → ℝ)} (hK : IsCompact K) (hK₀ : K ⊆ Ici 0) {x : ι → ℝ} (hx : 0 ≤ x)
    {W : Set (ι → ℝ)} (hW : W ∈ 𝓝[Ici 0] x) :
    L '' W ∈ 𝓝[L '' K] (L x) := by
  obtain ⟨U, hU, hUW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hW
  obtain ⟨V, hVU, hVo, hxV⟩ := _root_.mem_nhds_iff.mp hU
  let A := (Ici (0 : ι → ℝ))ᶜ ∪ L ⁻¹' (L '' W)
  have hA (w : ι → ℝ) (hw : 0 ≤ w) (he : L w = L x) : w ∈ interior A := by
    let c := fun s : ℝ ↦ (1 - s) • x + s • w
    have hc : Continuous c := by unfold c; fun_prop
    have hV : ∀ᶠ s in 𝓝[>] (0 : ℝ), c s ∈ V :=
      mem_nhdsWithin_of_mem_nhds
        (hc.continuousAt.preimage_mem_nhds (hVo.mem_nhds (by simpa [c] using hxV)))
    obtain ⟨s, hsV, hs, hs'⟩ := (hV.and (Ioo_mem_nhdsGT zero_lt_one)).exists
    have heq : L (c s) = L w := by
      rw [show c s = (1 - s) • x + s • w from rfl, map_add, map_smul, map_smul, he,
        ← add_smul, sub_add_cancel, one_smul]
    let T := fun z ↦ c s + (z - w)
    have hT : Continuous T := continuous_const.add (continuous_id.sub continuous_const)
    have hTw : T w = c s := by simp [T]
    have hpos : ∀ᶠ z in 𝓝 w, ∀ i, 0 ≤ z i → 0 ≤ T z i := by
      refine eventually_all.mpr fun i ↦ ?_
      have hx' : 0 ≤ (1 - s) * x i := mul_nonneg (sub_nonneg.mpr hs'.le) (hx i)
      rcases (show 0 ≤ w i from hw i).eq_or_lt with hi | hi
      · exact Eventually.of_forall fun z hz ↦ by
          change 0 ≤ (1 - s) * x i + s * w i + (z i - w i)
          rw [← hi, mul_zero, add_zero, sub_zero]
          exact add_nonneg hx' hz
      · have hti : 0 < T w i := by
          rw [hTw]
          exact add_pos_of_nonneg_of_pos hx' (mul_pos hs hi)
        filter_upwards [((isOpen_lt continuous_const
          ((continuous_apply i).comp hT)).mem_nhds hti)] with z hz
        exact fun _ ↦ le_of_lt hz
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hpos, hT.continuousAt.preimage_mem_nhds
      (hVo.mem_nhds (hTw.symm ▸ hsV))] with z hz hzV
    by_cases hz₀ : 0 ≤ z
    · refine Or.inr ⟨T z, hUW ⟨hVU hzV, fun i ↦ hz i (hz₀ i)⟩, ?_⟩
      change L (c s + (z - w)) = L z
      rw [map_add, map_sub, heq, add_sub_cancel]
    · exact Or.inl hz₀
  have hn : L x ∉ L '' (K \ interior A) := by
    rintro ⟨w, ⟨hw, hn⟩, he⟩
    exact hn (hA w (hK₀ hw) he)
  apply mem_nhdsWithin_iff_eventually.mpr
  filter_upwards [((hK.diff isOpen_interior).image L.continuous).isClosed.compl_mem_nhds hn]
    with y hy
  rintro ⟨w, hw, rfl⟩
  have hwA : w ∈ interior A := by
    by_contra h
    exact hy ⟨w, ⟨hw, h⟩, rfl⟩
  exact (show w ∈ A from interior_subset hwA).resolve_left (not_not.mpr (hK₀ hw))

namespace MomentModel

private noncomputable def radii (z : ι → ℂ) : ι → ℝ := fun i ↦ ‖z i‖ ^ 2

private noncomputable def polar (u : ι → ℝ) (a : ι → Circle) : ι → ℂ :=
  fun i ↦ (Real.sqrt (u i) : ℂ) * a i

section

omit [Fintype ι]

private theorem radii_nonneg (z : ι → ℂ) : 0 ≤ radii z := fun _ ↦ sq_nonneg _

private theorem radii_polar {u : ι → ℝ} (hu : 0 ≤ u) (a : ι → Circle) :
    radii (polar u a) = u := by
  funext i
  simp only [radii, polar, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (show 0 ≤ u i from hu i)]

private theorem polar_radii (z : ι → ℂ) :
    polar (radii z) (fun i ↦ Circle.exp (z i).arg) = z := by
  funext i
  simp only [polar, radii, Real.sqrt_sq (norm_nonneg _), Circle.coe_exp,
    Complex.norm_mul_exp_arg_mul_I]

private theorem image_radii_mem_nhdsWithin {W : Set (ι → ℂ)} {z : ι → ℂ} (hz : W ∈ 𝓝 z) :
    radii '' W ∈ 𝓝[Ici 0] (radii z) := by
  let a := fun i ↦ Circle.exp (z i).arg
  have hc : Continuous (fun u ↦ polar u a) := by unfold polar; fun_prop
  have h : polar (radii z) a = z := polar_radii z
  apply mem_nhdsWithin_iff_eventually.mpr
  filter_upwards [hc.continuousAt.preimage_mem_nhds (h.symm ▸ hz)] with u hu
  exact fun hu₀ ↦ ⟨_, hu, radii_polar hu₀ a⟩

end

private theorem mem_ball_iff {r : ℝ} (hr : 0 < r) (z : ι → ℂ) :
    z ∈ ball 0 r ↔ radii z ∈ univ.pi (fun _ ↦ Ico 0 (r ^ 2)) := by
  rw [mem_ball, dist_zero_right, pi_norm_lt_iff hr]
  constructor
  · exact fun hz i _ ↦ ⟨sq_nonneg _, pow_lt_pow_left₀ (hz i) (norm_nonneg _) (by decide)⟩
  · exact fun hz i ↦ (sq_lt_sq₀ (norm_nonneg _) hr.le).mp (hz i trivial).2

private theorem radii_ball {r : ℝ} (hr : 0 < r) :
    radii '' ball (0 : ι → ℂ) r = univ.pi (fun _ ↦ Ico 0 (r ^ 2)) := by
  refine Subset.antisymm (image_subset_iff.mpr fun z hz ↦ (mem_ball_iff hr z).mp hz)
    fun u hu ↦ ?_
  have h : radii (polar u 1) = u := radii_polar (fun i ↦ (hu i trivial).1) _
  exact ⟨_, (mem_ball_iff hr _).mpr (h.symm ▸ hu), h⟩

private theorem isConvexChart_radii {r : ℝ} (hr : 0 < r) :
    TauCeti.IsConvexChart radii (ball (0 : ι → ℂ) r) where
  isOpen := isOpen_ball
  convex_image := by
    rw [radii_ball hr]
    exact convex_pi fun _ _ ↦ convex_Ico _ _
  image_mem_nhdsWithin _ _ hW z hz := by
    have hs : radii '' ball (0 : ι → ℂ) r ⊆ Ici 0 := image_subset_iff.mpr fun y _ ↦ radii_nonneg y
    exact nhdsWithin_mono _ hs (image_radii_mem_nhdsWithin (hW.mem_nhds hz))
  isPreconnected_inter_preimage_singleton :=
    TauCeti.isPreconnected_inter_preimage_singleton_of_forall_mem_image fun u hu ↦ by
      rw [radii_ball hr] at hu
      have hu₀ : 0 ≤ u := fun i ↦ (hu i trivial).1
      have he : ball (0 : ι → ℂ) r ∩ radii ⁻¹' {u} = range (polar u) := by
        ext z
        constructor
        · rintro ⟨-, hz⟩
          rw [← (show radii z = u from hz)]
          exact ⟨_, polar_radii z⟩
        · rintro ⟨a, rfl⟩
          exact ⟨(mem_ball_iff hr _).mpr ((radii_polar hu₀ a).symm ▸ hu), radii_polar hu₀ a⟩
      rw [he]
      exact isPreconnected_range (by unfold polar; fun_prop)

private theorem isConvexChart_linearMap_radii (L : (ι → ℝ) →L[ℝ] E)
    {r : ℝ} (hr : 0 < r) : TauCeti.IsConvexChart (L ∘ radii) (ball 0 r) where
  isOpen := isOpen_ball
  convex_image := by
    rw [image_comp]
    exact (isConvexChart_radii hr).convex_image.linear_image L.toLinearMap
  image_mem_nhdsWithin W _ hW z hz := by
    rw [image_comp, image_comp, Function.comp_apply]
    have hk : IsCompact (radii '' closedBall (0 : ι → ℂ) r) :=
      (isCompact_closedBall _ _).image (by unfold radii; fun_prop)
    exact nhdsWithin_mono _ (image_mono (image_mono ball_subset_closedBall))
      (image_mem_nhdsWithin_linearMap_nonneg L hk (image_subset_iff.mpr fun y _ ↦ radii_nonneg y)
        (radii_nonneg z) (image_radii_mem_nhdsWithin (hW.mem_nhds hz)))
  isPreconnected_inter_preimage_singleton v := by
    let U := ball (0 : ι → ℂ) r
    have h := (isConvexChart_radii (ι := ι) hr)
    have hc := (h.convex_image.inter ((convex_singleton v).linear_preimage L.toLinearMap))
    have he : U ∩ (L ∘ radii) ⁻¹' {v} = U ∩ radii ⁻¹' (radii '' U ∩ L ⁻¹' {v}) :=
      Set.ext fun z ↦ ⟨fun hz ↦ ⟨hz.1, mem_image_of_mem _ hz.1, hz.2⟩, fun hz ↦ ⟨hz.1, hz.2.2⟩⟩
    rw [he]
    exact h.isPreconnected_inter_preimage hc.isPreconnected inter_subset_left

end MomentModel

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Adjoining free linear coordinates preserves a convexity chart on
taking the product with an open convex set. -/
theorem isConvexChart_id_prod {A : Type*} [TopologicalSpace A] {f : A → E}
    {U : Set A} (hf : TauCeti.IsConvexChart f U) {S : Set F} (ho : IsOpen S) (hc : Convex ℝ S) :
    TauCeti.IsConvexChart (Prod.map id f) (S ×ˢ U) where
  isOpen := ho.prod hf.isOpen
  convex_image := by
    rw [prodMap_image_prod, image_id]
    exact hc.prod hf.convex_image
  image_mem_nhdsWithin W hW hWo p hp := by
    obtain ⟨x, y⟩ := p
    obtain ⟨s, hs, t, ht, hst⟩ := mem_nhds_prod_iff.mp (hWo.mem_nhds hp)
    have htU : interior t ⊆ U := fun z hz ↦
      (hW (hst (show (x, z) ∈ s ×ˢ t from ⟨mem_of_mem_nhds hs, interior_subset hz⟩))).2
    rw [prodMap_image_prod, image_id, Prod.map_apply, id_eq, nhdsWithin_prod_eq]
    refine mem_of_superset (prod_mem_prod (mem_nhdsWithin_of_mem_nhds hs)
      (hf.image_mem_nhdsWithin _ htU isOpen_interior y (mem_interior_iff_mem_nhds.mpr ht))) ?_
    rintro ⟨a, b⟩ ⟨ha, ⟨z, hz, rfl⟩⟩
    exact ⟨(a, z), hst ⟨ha, interior_subset hz⟩, rfl⟩
  isPreconnected_inter_preimage_singleton v := by
    obtain ⟨a, b⟩ := v
    rw [← singleton_prod_singleton, preimage_prod_map_prod, preimage_id, prod_inter_prod]
    exact (hc.inter (convex_singleton _)).isPreconnected.prod
      (hf.isPreconnected_inter_preimage_singleton b)

open MomentModel in
/-- The weighted sum of squared moduli is open onto its convex image
on a complex polydisc, with connected fibers over the image. -/
theorem isConvexChart_weightedNormSq_ball (α : ι → E) {r : ℝ} (hr : 0 < r) :
    TauCeti.IsConvexChart (fun z : ι → ℂ ↦ ∑ i, ‖z i‖ ^ 2 • α i) (ball 0 r) := by
  let L : (ι → ℝ) →L[ℝ] E := ∑ i, (ContinuousLinearMap.proj i).smulRight (α i)
  have he : (fun z : ι → ℂ ↦ ∑ i, ‖z i‖ ^ 2 • α i) = L ∘ radii := by
    funext z
    simp only [Function.comp_apply, L, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, radii]
  rw [he]
  exact isConvexChart_linearMap_radii L hr

/-- A ball in the product sup norm centered on the free summand is a
convexity chart for the local moment model, with no restriction on the
weights (including zero weights). -/
theorem isConvexChart_momentModel_ball (α : ι → E) (y : F) {r : ℝ} (hr : 0 < r) :
    TauCeti.IsConvexChart (fun p : F × (ι → ℂ) ↦ (p.1, ∑ i, ‖p.2 i‖ ^ 2 • α i))
      (ball (y, 0) r) := by
  rw [← ball_prod_same]
  exact isConvexChart_id_prod (isConvexChart_weightedNormSq_ball α hr) isOpen_ball (convex_ball _ _)

/-- The linear moment model has arbitrarily small open convexity charts
at the origin. -/
theorem exists_isConvexChart_momentModel (α : ι → E) {W : Set (F × (ι → ℂ))} (hW : W ∈ 𝓝 0) :
    ∃ U ⊆ W, 0 ∈ U ∧ TauCeti.IsConvexChart
      (fun p : F × (ι → ℂ) ↦ (p.1, ∑ i, ‖p.2 i‖ ^ 2 • α i)) U := by
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hW
  exact ⟨_, hrW, mem_ball_self hr, isConvexChart_momentModel_ball α 0 hr⟩

end LeanGeometry
