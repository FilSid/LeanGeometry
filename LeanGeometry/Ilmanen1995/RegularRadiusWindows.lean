module

public import LeanGeometry.Ilmanen1995.ExcisedSliceBuffers
public import LeanGeometry.Ilmanen1995.ExcisedSliceRadii
import LeanGeometry.Ilmanen1995.RegularCut
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import TauCeti.Geometry.Manifold.Morse.CriticalPoints

/-! # Closed intervals of regular radii on the limit surface

For the choice on p. 24 of Ilmanen (1995), first reserve compact bands on
the limit surface away from the concentration set. Each interval can then
accommodate the radial projections of seam balls of small total diameter.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Metric Set Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {N E : Type*} [TopologicalSpace N] [ChartedSpace Plane N]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : N → E} {a b u v : ℝ} {y : E}

/-- A compact radial band strictly between `a` and `b`, including both regular endpoints. -/
public structure IsRegularRadiusWindow (G : N → E) (y : E) (a b u v : ℝ) : Prop where
  left : a < u
  lt : u < v
  right : v < b
  compact : IsCompact (G ⁻¹' {z | dist z y ∈ Icc u v})
  regular : ∀ r ∈ Icc u v, ∀ x, dist (G x) y ^ 2 = r ^ 2 →
    mvfderiv IP (fun z ↦ dist (G z) y ^ 2) x ≠ 0

private theorem contMDiff_dist_sq (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G) (y : E) :
    ContMDiff IP 𝓘(ℝ, ℝ) ∞ (fun z ↦ dist (G z) y ^ 2) := by
  simp only [dist_eq_norm]
  exact ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contMDiff.comp hG

variable [IsManifold IP ∞ N]

/-- A finite family of smooth charts covers the entire closed band. The squared
distance is the first coordinate and its derivative in that direction is one. -/
public theorem IsRegularRadiusWindow.exists_finite_product_charts
    (H : IsRegularRadiusWindow G y a b u v) (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G) :
    ∃ t : Finset (OpenPartialHomeomorph N Plane),
      G ⁻¹' {z | dist z y ∈ Icc u v} ⊆ ⋃ e ∈ t, e.source ∧
      ∀ e ∈ t, ContMDiffOn IP IP ∞ e e.source ∧ ContMDiffOn IP IP ∞ e.symm e.target ∧
        ∀ z ∈ e.target, dist (G (e.symm z)) y ^ 2 = z.1 ∧
          fderiv ℝ (fun w ↦ dist (G (e.symm w)) y ^ 2) z (1, 0) = 1 := by
  classical
  let K := G ⁻¹' {z | dist z y ∈ Icc u v}
  let f := fun x ↦ dist (G x) y ^ 2
  have hcharts (x : K) := exists_manifold_regular_product_chart (by simp : (∞ : ℕ∞ω) ≠ 0)
    isOpen_univ (contMDiff_dist_sq hG y).contMDiffOn (mem_univ x.val)
    (H.regular _ x.property x.val rfl)
  choose e he _ hsm hinv hfst using hcharts
  obtain ⟨s, hs⟩ := H.compact.elim_finite_subcover (fun x : K ↦ (e x).source)
    (fun x ↦ (e x).open_source) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, he _⟩)
  refine ⟨s.image e, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion₂.mpr ⟨e p, Finset.mem_image_of_mem e hp, hxp⟩
  · intro c hc
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
    refine ⟨hsm x, hinv x, fun z hz ↦ ?_⟩
    have heq : f ∘ (e x).symm =ᶠ[𝓝 z] Prod.fst := by
      filter_upwards [(e x).open_target.mem_nhds hz] with w hw
      exact (hfst x _ ((e x).map_target hw)).symm.trans (congrArg Prod.fst ((e x).right_inv hw))
    refine ⟨heq.eq_of_nhds, ?_⟩
    change fderiv ℝ (f ∘ (e x).symm) z (1, 0) = 1
    rw [heq.fderiv_eq, hasFDerivAt_fst.fderiv]
    rfl

variable [LindelofSpace N]

/-- A regular radius lies in a closed interval of regular radii when the
preimage of the original closed band is compact. -/
public theorem exists_regular_radius_window (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (y : E) (ha : 0 ≤ a) (hab : a < b)
    (hK : IsCompact (G ⁻¹' {z | dist z y ∈ Icc a b})) :
    ∃ u v, IsRegularRadiusWindow G y a b u v := by
  let ρ := fun x ↦ dist (G x) y
  let K := G ⁻¹' {z | dist z y ∈ Icc a b}
  let f := fun x ↦ ρ x ^ 2
  let B := ρ '' (K ∩ TauCeti.criticalPoints IP f)
  have hρ : Continuous ρ := hG.continuous.dist continuous_const
  have hB : IsClosed B :=
    ((hK.inter_right (TauCeti.isClosed_criticalPoints
      ((contMDiff_dist_sq hG y).of_le (by simp)))).image hρ).isClosed
  have hG₂ : ContMDiff IP 𝓘(ℝ, E) 2 G := hG.of_le (by simp)
  obtain ⟨r, hr, _, hreg, _⟩ := exists_regular_radius_avoiding_closedBalls hG₂ hG₂ y
    (∅ : Finset Unit) (fun _ ↦ 0) (fun _ ↦ 0) ha (by simp) (by simpa using sub_pos.mpr hab)
  have hrB : r ∉ B := by
    rintro ⟨x, ⟨_, hx⟩, rfl⟩
    exact hreg x rfl (TauCeti.mem_criticalPoints.mp hx)
  obtain ⟨u, v, _, huv, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
    (inter_mem (isOpen_Ioo.mem_nhds hr) (hB.isOpen_compl.mem_nhds hrB))
  have hlt := (Icc_mem_nhds_iff.mp huv).1.trans (Icc_mem_nhds_iff.mp huv).2
  have hu := (hsub (left_mem_Icc.mpr hlt.le)).1.1
  have hv := (hsub (right_mem_Icc.mpr hlt.le)).1.2
  refine ⟨u, v, hu, hlt, hv, ?_, ?_⟩
  · exact hK.of_isClosed_subset (isClosed_Icc.preimage hρ)
      (fun _ hx ↦ Ioo_subset_Icc_self (hsub hx).1)
  · intro s hs x hx hzero
    have he : ρ x = s := (sq_eq_sq₀ dist_nonneg (ha.trans (hsub hs).1.1.le)).mp hx
    apply (hsub hs).2
    exact ⟨x, ⟨show ρ x ∈ Icc a b from he.symm ▸ Ioo_subset_Icc_self (hsub hs).1,
      TauCeti.mem_criticalPoints.mpr hzero⟩, he⟩

omit [InnerProductSpace ℝ E] in
private theorem isCompact_radius_band [ProperSpace E] (y : E) (a b : ℝ) :
    IsCompact {z | dist z y ∈ Icc a b} :=
  (isCompact_closedBall y b).of_isClosed_subset
    (isClosed_Icc.preimage (continuous_id.dist continuous_const)) (fun _ hz ↦ hz.2)

/-- Reserve an outer interval and one interval at each active inner center
before selecting a material index or a seam cover. Their lengths all exceed
one common positive budget. Properness is needed only away from `Q`. -/
public theorem ExcisedSliceBuffer.exists_regular_radius_windows [ProperSpace E]
    {Q Z : Set E} {cap : E → ℝ} {δ : ℝ}
    (H : ExcisedSliceBuffer Q cap Z a b δ) (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (hproper : ∀ K : Set E, IsCompact K → K ⊆ Qᶜ → IsCompact (G ⁻¹' K)) :
    ∃ (u v : ℝ) (l h : E → ℝ) (η : ℝ), 0 < η ∧ η < v - u ∧
      IsRegularRadiusWindow G 0 a b u v ∧
      ∀ q ∈ Z, η < h q - l q ∧ IsRegularRadiusWindow G q (δ / 2) δ (l q) (h q) := by
  have hout : {z : E | dist z 0 ∈ Icc a b} ⊆ Qᶜ := by
    intro z hz hzQ
    exact disjoint_left.mp H.disjoint_norm_image hz ⟨z, hzQ, (dist_zero_right z).symm⟩
  obtain ⟨u, v, huv⟩ := exists_regular_radius_window hG 0 H.a_pos.le H.lt
    (hproper _ (isCompact_radius_band 0 a b) hout)
  have hδ := half_pos H.width_pos
  have h4 : δ ≤ 4 * δ := by linarith only [H.width_pos]
  have hin (q : E) (hq : q ∈ Z) : {z | dist z q ∈ Icc (δ / 2) δ} ⊆ Qᶜ := by
    intro z hz hzQ
    have hzq : z ∈ closedBall q (4 * δ) := mem_closedBall.mpr (hz.2.trans h4)
    have hzZ : z ∈ Z := by
      rw [← H.inter_closedBall_eq (left_mem_Icc.mpr H.lt.le)]
      exact ⟨hzQ, ball_subset_closedBall (H.inside q hq hzq)⟩
    have hne : q ≠ z := (dist_pos.mp (hδ.trans_le hz.1)).symm
    exact disjoint_left.mp (H.disjoint hq hzZ hne) hzq
      (mem_closedBall_self (H.width_pos.le.trans h4))
  choose! l h hw using fun q hq ↦ exists_regular_radius_window hG q hδ.le
    (half_lt_self H.width_pos) (hproper _ (isCompact_radius_band q _ _) (hin q hq))
  have hsmall : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ q ∈ Z, η < h q - l q :=
    (eventually_all_finite H.finite).mpr fun q hq ↦
      mem_of_superset (Ioo_mem_nhdsGT (sub_pos.mpr (hw q hq).lt)) (fun _ hη ↦ hη.2)
  obtain ⟨η, hη, hs⟩ := ((show ∀ᶠ η : ℝ in 𝓝[>] 0, η ∈ Ioo 0 (v - u) from
    Ioo_mem_nhdsGT (sub_pos.mpr huv.lt)).and hsmall).exists
  exact ⟨u, v, l, h, η, hη.1, hη.2, huv, fun q hq ↦ ⟨hs q hq, hw q hq⟩⟩

end LeanGeometry.Ilmanen1995
