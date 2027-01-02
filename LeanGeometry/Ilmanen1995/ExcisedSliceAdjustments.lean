module

public import LeanGeometry.Ilmanen1995.ExcisedSliceTransversality
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import LeanGeometry.Ilmanen1995.SmallVerticalHomotopy
public import LeanGeometry.Ilmanen1995.SupportedHomotopy
import LeanGeometry.Ilmanen1995.DisjointLevelAdjustments
import LeanGeometry.Ilmanen1995.RegularSphereComparison
import Mathlib.Topology.Order.LeftRightNhds

/-! # Simultaneous comparison of transverse excised slices

For the choices on pp. 24–25 of Ilmanen (1995), reserve the tolerances using
the limit map alone. Choose the regular cut spheres after seeing the material
map and the obstacles. This lets the derivative estimate on the complement
of the obstacles apply at every point of every chosen level.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M L N E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [LindelofSpace M]
    [IsManifold IP ∞ M] [TopologicalSpace L] [ChartedSpace Plane L] [LindelofSpace L]
    [IsManifold IP ∞ L] [TopologicalSpace N] [ChartedSpace Plane N]
    [T2Space N] [IsManifold IP ∞ N] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : N → E} {a b u v : ℝ} {y : E}

/-- Each regular window admits the comparison for all sufficiently small
common tolerances, uniformly in the open set, maps and finite obstacles. -/
private theorem eventually_exists_adjustment
    (H : IsRegularRadiusWindow G y a b u v)
    (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G) (ha : 0 ≤ a) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ V : Opens N, (∀ x, dist (G x) y ∈ Icc a b → x ∈ V) →
      ∀ F : N → E, ContMDiffOn IP 𝓘(ℝ, E) ∞ F V → (∀ z ∈ V, dist (F z) (G z) < ε) →
      ∀ {ι : Type} (t : Finset ι) (c : ι → E) (s : ι → ℝ),
        (∀ i ∈ t, 0 ≤ s i) → (∑ i ∈ t, 2 * s i) < ε →
        (∀ (γ : ℝ → N) (p : ℝ), ContMDiffAt IR IP ∞ γ p → γ p ∈ V →
          (∀ i ∈ t, F (γ p) ∉ closedBall (c i) (s i)) →
          ‖deriv (F ∘ γ) p - deriv (G ∘ γ) p‖ ≤ 2 * ε * ‖deriv (G ∘ γ) p‖) →
        ∀ X : M → E, ContMDiff IP 𝓘(ℝ, E) ∞ X →
        ∀ Y : L → E, ContMDiff IP 𝓘(ℝ, E) ∞ Y →
        ∃ r ∈ Ioo a b, IsRegularSeamFreeSphere X Y t c s y r ∧
          ∃ e : Diffeomorph IP IP N N ∞,
            (∀ x, dist (G x) y ∉ Ioo a b → e x = x) ∧
            HasSmallSupportedHomotopy e {x | dist (G x) y ∈ Ioo a b} G κ ∧
            (∀ x ∈ V, F (e x) ∈ ball y r ↔ G x ∈ ball y r) ∧
            (∀ x ∈ V, F (e x) ∈ closedBall y r ↔ G x ∈ closedBall y r) := by
  obtain ⟨l,h,ζ,ρ,hl,hlh,hh,hζ,hρ,_,hcmp⟩ :=
    H.exists_small_supported_sphere_comparison hG (ha.trans H.left.le) hκ
  filter_upwards [Ioo_mem_nhdsGT hζ,Ioo_mem_nhdsGT hρ,Ioo_mem_nhdsGT (sub_pos.mpr hlh)]
    with ε hεζ hερ hεh
  intro V hV F hF hclose ι t c s hs hsum hvel X hX Y hY
  obtain ⟨r,hr,hdis,hmat,hlim⟩ := exists_regular_radius_avoiding_closedBalls
    (hX.of_le (by simp)) (hY.of_le (by simp)) y t c s ((ha.trans H.left.le).trans hl.le)
    hs (hsum.trans hεh.2)
  have hv : G ⁻¹' {z | dist z y ∈ Icc u v} ⊆ (V : Set N) :=
    fun x hx ↦ hV x (Icc_subset_Icc H.left.le H.right.le hx)
  obtain ⟨e,hhom,hfix,_,_,hlt,_,heq,_⟩ := hcmp V hv F hF
    (fun z hz ↦ (hclose z hz).trans hεζ.2) r hr (by
      intro γ p hγ hp hz
      exact (hvel γ p hγ hp (fun i hi ↦ disjoint_left.mp (hdis i hi)
        (mem_sphere.mpr hz))).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hερ.2.le (by norm_num)) (norm_nonneg _)))
  refine ⟨r,⟨H.left.trans (hl.trans hr.1),hr.2.trans (hh.trans H.right)⟩,
    ⟨hdis,hmat,hlim⟩,e,fun x hx ↦ (hfix x fun hz ↦
      hx (Ioo_subset_Ioo H.left.le H.right.le hz)).1,
    hhom.mono (fun _ hx ↦ Ioo_subset_Ioo H.left.le H.right.le hx),hlt,?_⟩
  intro x hx
  simpa only [mem_closedBall,le_iff_lt_or_eq] using or_congr (hlt x hx) (heq x hx)

/-- Choose the spatial, velocity and total diameter tolerances before the
perturbation, the obstacles and both maps to be cut. The same radii give
transverse cuts on the material and filled surfaces and an adjustment
comparing the complete excised slices with every mapped track of diameter
bounded by the prescribed tolerance, independently of the number of holes. -/
public theorem ExcisedSliceBuffer.exists_small_supported_slice_adjustments
    [LindelofSpace N] [ProperSpace E]
    {Q Z : Set E} {cap : E → ℝ} {δ : ℝ}
    (H : ExcisedSliceBuffer Q cap Z a b δ) (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (hproper : ∀ K : Set E, IsCompact K → K ⊆ Qᶜ → IsCompact (G ⁻¹' K))
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ ζ ρ η : ℝ, 0 < ζ ∧ ρ ∈ Ioc 0 (1 / 2) ∧ 0 < η ∧
      ∀ V : Opens N, (∀ x, dist (G x) 0 ∈ Icc a b → x ∈ V) →
      (∀ q ∈ Z, ∀ x, dist (G x) q ∈ Icc (δ / 2) δ → x ∈ V) →
      ∀ F : N → E, ContMDiffOn IP 𝓘(ℝ, E) ∞ F V → (∀ z ∈ V, dist (F z) (G z) < ζ) →
      ∀ {ι : Type} (t : Finset ι) (c : ι → E) (s : ι → ℝ),
        (∀ i ∈ t, 0 ≤ s i) → (∑ i ∈ t, 2 * s i) < η →
        (∀ (γ : ℝ → N) (p : ℝ), ContMDiffAt IR IP ∞ γ p → γ p ∈ V →
          (∀ i ∈ t, F (γ p) ∉ closedBall (c i) (s i)) →
          ‖deriv (F ∘ γ) p - deriv (G ∘ γ) p‖ ≤ 2 * ρ * ‖deriv (G ∘ γ) p‖) →
        ∀ X : M → E, ContMDiff IP 𝓘(ℝ, E) ∞ X →
        ∀ Y : L → E, ContMDiff IP 𝓘(ℝ, E) ∞ Y →
        ∃ R ∈ Ioo a b, ∃ r : E → ℝ, (∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ) ∧
          IsRegularSeamFreeSphere X Y t c s 0 R ∧
          (∀ q ∈ Z, IsRegularSeamFreeSphere X Y t c s q (r q)) ∧
          ∃ e : Diffeomorph IP IP N N ∞,
            (∀ x ∉ V, e x = x ∧ e.symm x = x) ∧
            HasSmallSupportedHomotopy e V G κ ∧
            (∀ x ∈ V, F (e x) ∈ (closedBall 0 R \ ⋃ q ∈ Q, ball q (r q)) ↔
              G x ∈ (closedBall 0 R \ ⋃ q ∈ Q, ball q (r q))) ∧
            ∀ x ∈ V, F (e x) ∈ (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) ↔
              G x ∈ (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) := by
  classical
  obtain ⟨u,v,l,h,_,_,_,ho,hi⟩ := H.exists_regular_radius_windows hG hproper
  have hout := eventually_exists_adjustment (M := M) (L := L) ho hG H.a_pos.le hκ
  have hinn := (eventually_all_finite H.finite).mpr fun q hq ↦
    eventually_exists_adjustment (M := M) (L := L) (hi q hq).2 hG (half_pos H.width_pos).le hκ
  have hhalf : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨ε,hε,hout',hinn'⟩ := (hhalf.and (hout.and hinn)).exists
  refine ⟨ε,ε,ε,hε.1,⟨hε.1,hε.2.le⟩,hε.1,?_⟩
  intro V hVo hVi F hF hclose ι t c s hs hsum hvel X hX Y hY
  obtain ⟨R,hR,hregO,e,he,hhom,helt,hele⟩ :=
    hout' V hVo F hF hclose t c s hs hsum hvel X hX Y hY
  choose r hr hregI hcomp using fun q : Z ↦
    hinn' q.val q.property V (hVi q.val q.property) F hF hclose t c s hs hsum hvel X hX Y hY
  obtain ⟨d,hd⟩ := exists_between (half_lt_self H.width_pos)
  let r' (q : E) := if hq : q ∈ Z then r ⟨q,hq⟩ else d
  have hr' (q) (_ : q ∈ Q) : r' q ∈ Ioo (δ / 2) δ := by
    by_cases hq : q ∈ Z
    · simpa only [r',dite_eq_left hq] using hr ⟨q,hq⟩
    · simpa only [r',dite_eq_right hq,mem_Ioo] using hd
  have hreg (q) (hq : q ∈ Z) : IsRegularSeamFreeSphere X Y t c s q (r' q) := by
    simpa only [r',dite_eq_left hq] using hregI ⟨q,hq⟩
  have hinner (q) (hq : q ∈ Z) : ∃ ψ : Diffeomorph IP IP N N ∞,
      (∀ x, dist (G x) q ∉ Ioo (δ / 2) δ → ψ x = x) ∧
      HasSmallSupportedHomotopy ψ {x | dist (G x) q ∈ Ioo (δ / 2) δ} G κ ∧
      (∀ x ∈ V, F (ψ x) ∈ ball q (r' q) ↔ G x ∈ ball q (r' q)) ∧
      ∀ x ∈ V, F (ψ x) ∈ closedBall q (r' q) ↔ G x ∈ closedBall q (r' q) := by
    simpa only [r',dite_eq_left hq] using hcomp ⟨q,hq⟩
  have hvo (x) (hx : dist (G x) 0 ∈ Ioo a b) := hVo x (Ioo_subset_Icc_self hx)
  have hvi (q) (hq : q ∈ Z) (x) (hx : dist (G x) q ∈ Ioo (δ / 2) δ) :=
    hVi q hq x (Ioo_subset_Icc_self hx)
  obtain ⟨Φ,hfix,hΦ,_,_,hcut,hclosed⟩ := H.exists_excisedSlice_of_disjoint
    (fun e T ↦ HasSmallSupportedHomotopy e T G κ) (HasSmallSupportedHomotopy.id ∅ G hκ)
    (fun hf hs ↦ hf.mono hs) (fun hd hf hg ↦ hg.comp_disjoint hf hd) hR hr' G F
    hvo hvi ⟨e,he,hhom,helt,hele⟩ hinner
  exact ⟨R,hR,r',hr',hregO,hreg,Φ,fun x hx ↦
    hfix x (fun ht ↦ hx (hvo x ht)) (fun q hq ht ↦ hx (hvi q hq x ht)),hΦ,hclosed,hcut⟩

/-- Choose the spatial, velocity and total diameter tolerances before the
perturbation, the obstacles and both maps to be cut. The same radii give
transverse cuts on the material and filled surfaces and an adjustment
comparing the complete excised slices on the prescribed open set. -/
public theorem ExcisedSliceBuffer.exists_supported_slice_adjustments
    [LindelofSpace N] [ProperSpace E]
    {Q Z : Set E} {cap : E → ℝ} {δ : ℝ}
    (H : ExcisedSliceBuffer Q cap Z a b δ) (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (hproper : ∀ K : Set E, IsCompact K → K ⊆ Qᶜ → IsCompact (G ⁻¹' K)) :
    ∃ ζ ρ η : ℝ, 0 < ζ ∧ ρ ∈ Ioc 0 (1 / 2) ∧ 0 < η ∧
      ∀ V : Opens N, (∀ x, dist (G x) 0 ∈ Icc a b → x ∈ V) →
      (∀ q ∈ Z, ∀ x, dist (G x) q ∈ Icc (δ / 2) δ → x ∈ V) →
      ∀ F : N → E, ContMDiffOn IP 𝓘(ℝ, E) ∞ F V → (∀ z ∈ V, dist (F z) (G z) < ζ) →
      ∀ {ι : Type} (t : Finset ι) (c : ι → E) (s : ι → ℝ),
        (∀ i ∈ t, 0 ≤ s i) → (∑ i ∈ t, 2 * s i) < η →
        (∀ (γ : ℝ → N) (p : ℝ), ContMDiffAt IR IP ∞ γ p → γ p ∈ V →
          (∀ i ∈ t, F (γ p) ∉ closedBall (c i) (s i)) →
          ‖deriv (F ∘ γ) p - deriv (G ∘ γ) p‖ ≤ 2 * ρ * ‖deriv (G ∘ γ) p‖) →
        ∀ X : M → E, ContMDiff IP 𝓘(ℝ, E) ∞ X →
        ∀ Y : L → E, ContMDiff IP 𝓘(ℝ, E) ∞ Y →
        ∃ R ∈ Ioo a b, ∃ r : E → ℝ, (∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ) ∧
          IsRegularSeamFreeSphere X Y t c s 0 R ∧
          (∀ q ∈ Z, IsRegularSeamFreeSphere X Y t c s q (r q)) ∧
          ∃ e : Diffeomorph IP IP N N ∞,
            (∀ x ∉ V, e x = x ∧ e.symm x = x) ∧
            HasSupportedHomotopy e V ∧
            (∀ x ∈ V, F (e x) ∈ (closedBall 0 R \ ⋃ q ∈ Q, ball q (r q)) ↔
              G x ∈ (closedBall 0 R \ ⋃ q ∈ Q, ball q (r q))) ∧
            ∀ x ∈ V, F (e x) ∈ (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) ↔
              G x ∈ (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) := by
  obtain ⟨ζ, ρ, η, hζ, hρ, hη, h⟩ :=
    H.exists_small_supported_slice_adjustments (M := M) (L := L) hG hproper zero_lt_one
  refine ⟨ζ, ρ, η, hζ, hρ, hη, ?_⟩
  intro V hVo hVi F hF hclose ι t c s hs hsum hvel X hX Y hY
  obtain ⟨R, hR, r, hr, ho, hi, e, he, hhom, hrest⟩ :=
    h V hVo hVi F hF hclose t c s hs hsum hvel X hX Y hY
  exact ⟨R, hR, r, hr, ho, hi, e, he, hhom.supported, hrest⟩

/-- Keep just the open cut comparison at the chosen transverse levels. -/
public theorem ExcisedSliceBuffer.exists_excised_slice_adjustments
    [LindelofSpace N] [ProperSpace E]
    {Q Z : Set E} {cap : E → ℝ} {δ : ℝ}
    (H : ExcisedSliceBuffer Q cap Z a b δ) (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (hproper : ∀ K : Set E, IsCompact K → K ⊆ Qᶜ → IsCompact (G ⁻¹' K)) :
    ∃ ζ ρ η : ℝ, 0 < ζ ∧ ρ ∈ Ioc 0 (1 / 2) ∧ 0 < η ∧
      ∀ V : Opens N, (∀ x, dist (G x) 0 ∈ Icc a b → x ∈ V) →
      (∀ q ∈ Z, ∀ x, dist (G x) q ∈ Icc (δ / 2) δ → x ∈ V) →
      ∀ F : N → E, ContMDiffOn IP 𝓘(ℝ, E) ∞ F V → (∀ z ∈ V, dist (F z) (G z) < ζ) →
      ∀ {ι : Type} (t : Finset ι) (c : ι → E) (s : ι → ℝ),
        (∀ i ∈ t, 0 ≤ s i) → (∑ i ∈ t, 2 * s i) < η →
        (∀ (γ : ℝ → N) (p : ℝ), ContMDiffAt IR IP ∞ γ p → γ p ∈ V →
          (∀ i ∈ t, F (γ p) ∉ closedBall (c i) (s i)) →
          ‖deriv (F ∘ γ) p - deriv (G ∘ γ) p‖ ≤ 2 * ρ * ‖deriv (G ∘ γ) p‖) →
        ∀ X : M → E, ContMDiff IP 𝓘(ℝ, E) ∞ X →
        ∀ Y : L → E, ContMDiff IP 𝓘(ℝ, E) ∞ Y →
        ∃ R ∈ Ioo a b, ∃ r : E → ℝ, (∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ) ∧
          IsRegularSeamFreeSphere X Y t c s 0 R ∧
          (∀ q ∈ Z, IsRegularSeamFreeSphere X Y t c s q (r q)) ∧
          ∃ e : Diffeomorph IP IP N N ∞,
            (∀ x ∉ V, e x = x ∧ e.symm x = x) ∧
            ∀ x ∈ V, F (e x) ∈ (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) ↔
              G x ∈ (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) := by
  obtain ⟨ζ,ρ,η,hζ,hρ,hη,h⟩ :=
    H.exists_supported_slice_adjustments (M := M) (L := L) hG hproper
  refine ⟨ζ,ρ,η,hζ,hρ,hη,?_⟩
  intro V hVo hVi F hF hclose ι t c s hs hsum hvel X hX Y hY
  obtain ⟨R,hR,r,hr,ho,hi,e,hfix,_,_,hcut⟩ :=
    h V hVo hVi F hF hclose t c s hs hsum hvel X hX Y hY
  exact ⟨R,hR,r,hr,ho,hi,e,hfix,hcut⟩

end LeanGeometry.Ilmanen1995
