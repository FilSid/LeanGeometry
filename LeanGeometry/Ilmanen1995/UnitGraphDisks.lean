module

public import LeanGeometry.Ilmanen1995.UnitGraphEstimates
public import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Convex domains and open disks for the whole graphs in Step 2

This strengthens the topology of the individual limit patches in Ilmanen (1995),
p. 23, at (23). It does not address the disks with boundary or overlaps on p. 24.
Use a single earlier scale with the same height to control the height on a full
parameter ball. A supporting plane inequality gives convexity of the squared
ambient distance there. Closedness of the inner support rules out gaps in its
open graph domain by connectedness of the sublevel set.
-/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory Set Topology
open scoped ContDiff Manifold InnerProductSpace

section Convexity

variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : Set X} {H : X → E} {C : ℝ}

private theorem graph_taylor_bound (hD : Convex ℝ D) (hc : ∀ x ∈ D, ContDiffAt ℝ ∞ H x)
    (hC : 0 ≤ C) (hb : ∀ x ∈ D, ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ C)
    {z x : X} (hz : z ∈ D) (hx : x ∈ D) :
    ‖H x - H z - fderiv ℝ H z (x - z)‖ ≤ C * ‖x - z‖ * ‖x - z‖ := by
  have hsub := hD.segment_subset hz hx
  refine (convex_segment z x).norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy ↦ (hc y (hsub hy)).differentiableAt (by simp)) ?_
    (left_mem_segment ℝ z x) (right_mem_segment ℝ z x)
  intro y hy
  have hy' := Metric.mem_closedBall.mp (segment_subset_closedBall_left z x hy)
  rw [dist_comm z x, dist_eq_norm, dist_eq_norm] at hy'
  refine le_trans (hD.norm_image_sub_le_of_norm_fderiv_le ?_ hb hz (hsub hy))
    (mul_le_mul_of_nonneg_left hy' hC)
  exact fun w hw ↦ ((hc w hw).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero

private theorem convexOn_graph_sq (hD : Convex ℝ D) (hc : ∀ x ∈ D, ContDiffAt ℝ ∞ H x)
    (hC : 0 ≤ C) (hb : ∀ x ∈ D, ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ C)
    (hh : ∀ x ∈ D, 2 * ‖H x‖ * C ≤ 1) :
    ConvexOn ℝ D (fun x ↦ ‖x‖ ^ 2 + ‖H x‖ ^ 2) := by
  refine ⟨hD, ?_⟩
  intro x hx y hy a b ha hb' hab
  let z := a • x + b • y
  have hz : z ∈ D := hD hx hy ha hb' hab
  let T := fderiv ℝ H z
  have support (w : X) (hw : w ∈ D) :
      ‖z‖ ^ 2 + ‖H z‖ ^ 2 + 2 * (⟪w - z, z⟫_ℝ + ⟪T (w - z), H z⟫_ℝ) ≤
        ‖w‖ ^ 2 + ‖H w‖ ^ 2 := by
    have he : 2 * |⟪H w - H z - T (w - z), H z⟫_ℝ| ≤ ‖w - z‖ ^ 2 := by
      calc
        _ ≤ 2 * ((C * ‖w - z‖ * ‖w - z‖) * ‖H z‖) :=
          mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (graph_taylor_bound hD hc hC hb hz hw)
              (norm_nonneg _))) (by norm_num)
        _ = (2 * ‖H z‖ * C) * ‖w - z‖ ^ 2 := by ring
        _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) (hh z hz)
    have he' := (mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num : (0:ℝ) ≤ 2)).trans he
    have hp := sq_nonneg ‖H w - H z‖
    rw [norm_sub_sq_real] at hp
    rw [norm_sub_sq_real, inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq] at he'
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    linarith only [hp, he']
  have hzero : a • (x - z) + b • (y - z) = 0 := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    exact sub_self z
  have h1 := congrArg (fun w ↦ ⟪w, z⟫_ℝ) hzero
  have h2 := congrArg (fun w ↦ ⟪T w, H z⟫_ℝ) hzero
  simp only [map_add, map_smul, map_zero, inner_add_left, real_inner_smul_left,
    inner_zero_left] at h1 h2
  change ‖z‖ ^ 2 + ‖H z‖ ^ 2 ≤ a * (‖x‖ ^ 2 + ‖H x‖ ^ 2) + b * (‖y‖ ^ 2 + ‖H y‖ ^ 2)
  linarith only [mul_le_mul_of_nonneg_left (support x hx) ha,
    mul_le_mul_of_nonneg_left (support y hy) hb', h1, h2,
    congrArg (fun t ↦ t * (‖z‖ ^ 2 + ‖H z‖ ^ 2)) hab]

end Convexity

section Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Z Y : Set E} {p : E} {L : Submodule ℝ E} {H : L → E} {R S r s δ κ : ℝ}

private theorem convex_graph_sublevel (h : HasGraphEstimateOnBall Y p L H R S κ)
    (hκ : κ ≤ 1 / 2) (hR : 0 < R) (hs : 0 < s) (hsS : s ≤ S / 2) :
    ContinuousOn H (Metric.ball 0 s) ∧ (∀ a ∈ Metric.ball (0 : L) s, H a ∈ Lᗮ) ∧
    Convex ℝ (Metric.ball (0 : L) s ∩ (fun a : L ↦ p + (a : E) + H a) ⁻¹' Metric.ball p s) := by
  obtain ⟨_, _, _, D, ho, hi, _, _, hc, hn, hb⟩ := h
  have hsub : Metric.ball (0 : L) s ⊆ D := (Metric.ball_subset_ball hsS).trans hi
  have hcd (a : L) (ha : a ∈ Metric.ball (0 : L) s) := hc.contDiffAt (ho.mem_nhds (hsub ha))
  refine ⟨hc.continuousOn.mono hsub, fun a ha ↦ hn a (hsub ha), ?_⟩
  have hbounds (a : L) (ha : a ∈ Metric.ball (0 : L) s) :
      ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) a) ≤ 1 / R ∧ 2 * ‖H a‖ * (1 / R) ≤ 1 := by
    have ha' := hsub ha
    have hsum := (hb a ha' a ha' a ha' a ha').trans hκ
    have hh : 0 ≤ ‖H a‖ / R := by positivity
    have hd := norm_nonneg (fderiv ℝ H a)
    have hd' := mul_nonneg hR.le (sq_nonneg ‖fderiv ℝ H a‖)
    have hdd : 0 ≤ R * ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) a) :=
      mul_nonneg hR.le (ContinuousLinearMap.opNorm_nonneg _)
    constructor
    · rw [le_div_iff₀' hR]
      linarith only [hsum, hh, hd, hd']
    rw [mul_assoc, ← div_eq_mul_one_div]
    linarith only [hsum, hd, hd', hdd]
  have hv := convexOn_graph_sq (convex_ball (0 : L) s) hcd (by positivity : 0 ≤ 1 / R)
    (fun a ha ↦ (hbounds a ha).1) (fun a ha ↦ (hbounds a ha).2)
  convert hv.convex_lt (s ^ 2) using 1
  ext a
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
  refine and_congr_right fun ha ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm, show p + (a : E) + H a - p = (a : E) + H a by abel,
    ← sq_lt_sq₀ (norm_nonneg _) hs.le, norm_add_sq_real,
    (L.mem_orthogonal _).mp (hn a (hsub ha)) a a.property]
  simp

variable [FiniteDimensional ℝ E]

private theorem graph_projection (p : E) (a : L) (ha : H a ∈ Lᗮ) :
    L.orthogonalProjectionOnto (p + (a : E) + H a - p) = a := by
  rw [show p + (a : E) + H a - p = (a : E) + H a by abel, map_add,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal ha, add_zero,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

private theorem graph_domain_eq (hZ : IsClosed Z) {Ω : Set L} (ho : IsOpen Ω) (hz : 0 ∈ Ω)
    (hout : Ω ⊆ Metric.ball 0 s)
    (he : (fun a : L ↦ p + (a : E) + H a) '' Ω = Z ∩ Metric.ball p s)
    (hc : ContinuousOn H (Metric.ball 0 s)) (hn : ∀ a ∈ Metric.ball (0 : L) s, H a ∈ Lᗮ)
    (hv : Convex ℝ (Metric.ball (0 : L) s ∩
      (fun a : L ↦ p + (a : E) + H a) ⁻¹' Metric.ball p s)) :
    Ω = Metric.ball (0 : L) s ∩ (fun a : L ↦ p + (a : E) + H a) ⁻¹' Metric.ball p s := by
  let F := fun a : L ↦ p + (a : E) + H a
  have hF : ContinuousOn F (Metric.ball 0 s) :=
    (continuousOn_const.add L.subtypeL.continuous.continuousOn).add hc
  have hin (a : L) (ha : a ∈ Ω) : F a ∈ Z ∩ Metric.ball p s :=
    he ▸ mem_image_of_mem F ha
  have hi : Ω ⊆ Metric.ball (0 : L) s ∩ F ⁻¹' Metric.ball p s :=
    fun a ha ↦ ⟨hout ha, (hin a ha).2⟩
  refine Subset.antisymm hi (hv.isPreconnected.subset_left_of_subset_union ho
    (hF.isOpen_inter_preimage Metric.isOpen_ball hZ.isOpen_compl) ?_ ?_ ⟨0, hi hz, hz⟩)
  · exact disjoint_left.mpr fun a ha ha' ↦ ha'.2 (hin a ha).1
  rintro a ⟨ha, ha'⟩
  by_cases h : F a ∈ Z
  · left
    have hmem : F a ∈ (fun b : L ↦ p + (b : E) + H b) '' Ω := he.symm ▸ ⟨h, ha'⟩
    obtain ⟨b, hb, heq⟩ := hmem
    change p + (b : E) + H b = F a at heq
    have hab : b = a := by
      rw [← graph_projection p b (hn b (hout hb)), heq]
      exact graph_projection p a (hn a ha)
    exact hab ▸ hb
  exact Or.inr ⟨ha, h⟩

private theorem graph_homeomorph {Ω : Set L}
    (he : (fun a : L ↦ p + (a : E) + H a) '' Ω = Z ∩ Metric.ball p s)
    (hc : ContinuousOn H Ω) (hn : ∀ a ∈ Ω, H a ∈ Lᗮ) :
    ∃ e : Ω ≃ₜ ↥(Z ∩ Metric.ball p s), ∀ a : Ω, (e a : E) = p + (a.val : E) + H a := by
  let F := fun a : L ↦ p + (a : E) + H a
  let P := fun x : E ↦ L.orthogonalProjectionOnto (x - p)
  have hF : ContinuousOn F Ω :=
    (continuousOn_const.add L.subtypeL.continuous.continuousOn).add hc
  have hP : Continuous P := L.orthogonalProjectionOnto.continuous.comp (continuous_id.sub continuous_const)
  have hpf (a : L) (ha : a ∈ Ω) : P (F a) = a := graph_projection p a (hn a ha)
  have him (y : E) (hy : y ∈ Z ∩ Metric.ball p s) : P y ∈ Ω ∧ F (P y) = y := by
    rw [← he] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    change P (F a) ∈ Ω ∧ F (P (F a)) = F a
    rw [hpf a ha]
    exact ⟨ha, rfl⟩
  let e : Ω ≃ₜ ↥(Z ∩ Metric.ball p s) := {
    toFun := fun a ↦ ⟨F a, he ▸ mem_image_of_mem F a.property⟩
    invFun := fun y ↦ ⟨P y, (him y y.property).1⟩
    left_inv := fun a ↦ Subtype.ext (hpf _ a.property)
    right_inv := fun y ↦ Subtype.ext (him _ y.property).2
    continuous_toFun := hF.domRestrict.subtype_mk _
    continuous_invFun := (hP.comp continuous_subtype_val).subtype_mk _ }
  exact ⟨e, fun _ ↦ rfl⟩

private theorem convex_domain_disk {Ω : Set L} (hL : Module.finrank ℝ L = 2)
    (ho : IsOpen Ω) (hz : 0 ∈ Ω) (hv : Convex ℝ Ω) (hout : Ω ⊆ Metric.ball 0 s) :
    Nonempty (Ω ≃ₜ ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  obtain ⟨e, he, _⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hv
    (ho.interior_eq.symm ▸ (show Ω.Nonempty from ⟨0, hz⟩)) (Metric.isBounded_ball.subset hout)
  rw [ho.interior_eq] at he
  have h : Nonempty (L ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    rw [← hL]
    exact ⟨(stdOrthonormalBasis ℝ L).repr⟩
  obtain ⟨i⟩ := h
  have hi := i.image_ball 0 1
  rw [map_zero] at hi
  exact ⟨((e.image Ω).trans (Homeomorph.setCongr he)).trans
    ((i.toHomeomorph.image _).trans (Homeomorph.setCongr hi))⟩

/-- A single smooth graph over a convex domain, homeomorphic via that very graph
map to the whole patch. The last homeomorphism identifies the patch with the
ordinary open two-disk. All four estimates hold on this same domain. -/
@[expose] public def HasConvexGraphDiskOnBall (Z : Set E) (p : E)
    (L : Submodule ℝ E) (H : L → E) (r s δ : ℝ) : Prop :=
  ∃ Ω : Set L, IsOpen Ω ∧ Metric.ball (0 : L) (s / 2) ⊆ Ω ∧ Ω ⊆ Metric.ball 0 s ∧
    Ω = Metric.ball (0 : L) s ∩ (fun a : L ↦ p + (a : E) + H a) ⁻¹' Metric.ball p s ∧
    Convex ℝ Ω ∧ StarConvex ℝ (0 : L) Ω ∧ IsConnected Ω ∧ ContractibleSpace Ω ∧
    (fun a : L ↦ p + (a : E) + H a) '' Ω = Z ∩ Metric.ball p s ∧
    ContDiffOn ℝ ∞ H Ω ∧ (∀ a ∈ Ω, H a ∈ Lᗮ) ∧
    (∀ a ∈ Ω, ∀ b ∈ Ω, ∀ c ∈ Ω, ∀ d ∈ Ω,
      ‖H a‖ / r + ‖fderiv ℝ H b‖ + r * ‖fderiv ℝ H c‖ ^ 2 +
        r * ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) d) ≤ δ) ∧
    (∃ e : Ω ≃ₜ ↥(Z ∩ Metric.ball p s), ∀ a : Ω, (e a : E) = p + (a.val : E) + H a) ∧
    Nonempty (↥(Z ∩ Metric.ball p s) ≃ₜ ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))

/-- A larger estimate for the same height, even for a different set, suffices
for convexity and disk topology of the whole inner graph on a closed support.
Only the larger estimate needs a small tolerance. -/
public theorem HasGraphEstimateOnBall.convex_graph_disk
    (h : HasGraphEstimateOnBall Z p L H r s δ) (hZ : IsClosed Z)
    (hlarge : HasGraphEstimateOnBall Y p L H R S κ) (hκ : κ ≤ 1 / 2)
    (hR : 0 < R) (hs : 0 < s) (hsS : s ≤ S / 2) :
    HasConvexGraphDiskOnBall Z p L H r s δ := by
  obtain ⟨hL, _, _, Ω, ho, hi, hout, he, hc, hn, hb⟩ := h
  have hz := hi (Metric.mem_ball_self (half_pos hs))
  obtain ⟨hc', hn', hv⟩ := convex_graph_sublevel hlarge hκ hR hs hsS
  have heq := graph_domain_eq hZ ho hz hout he hc' hn' hv
  have hconv : Convex ℝ Ω := heq.symm ▸ hv
  obtain ⟨e, he'⟩ := graph_homeomorph he hc.continuousOn hn
  obtain ⟨i⟩ := convex_domain_disk hL ho hz hconv hout
  exact ⟨Ω, ho, hi, hout, heq, hconv, hconv.starConvex hz, hconv.isConnected ⟨0, hz⟩,
    hconv.contractibleSpace ⟨0, hz⟩, he, hc, hn, hb, ⟨e, he'⟩, ⟨e.symm.trans i⟩⟩

end Graph

open ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ ν : ℝ → Measure E} {σ : ℝ → Measure M} {y : E} {T : ℝ}
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d : ℝ} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular]
    {C : ℝ} {B : ℝ → ℝ}

/-- Step 2 whole graphs as embedded topological open disks. Keep the planes,
heights and both tolerances of `unit_component_graph_estimates`, taking a
possibly smaller radius threshold. This concerns each limit support separately. -/
public theorem HasIntegralGaussianBlowup.unit_component_graph_disks
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
      ∀ p ∈ (ν (-1)).support \ Q, ∃ m : ℕ, 0 < m ∧ θ p = m ∧
        ∃ (L : Fin m → Submodule ℝ E) (H : ∀ j, L j → E),
          ∀ η > 0, ∀ δ > 0, ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ s ∈ Icc (r/4) (r/2),
            ∃ V : Fin m → Measure (SurfaceVarifoldPoint E),
              HasEmbeddedComponentSequence S p (r/4) s η V ∧ HasLocalUnitComponents W θ p s V ∧
              (∀ z ∈ Metric.ball p s, θ z =
                (Nat.card {j // z ∈ (surfaceVarifoldMass (V j)).support} : ℝ)) ∧
              ∃ e : Equiv.Perm (Fin m), ∀ j,
                HasGraphEstimateOnBall (surfaceVarifoldMass (V j)).support p
                  (L (e j)) (H (e j)) r s δ ∧
                HasConvexGraphDiskOnBall (surfaceVarifoldMass (V j)).support p
                  (L (e j)) (H (e j)) r s δ := by
  filter_upwards [h.unit_component_graph_estimates hsel] with ε hε
  obtain ⟨Q, hQ, hq⟩ := hε
  refine ⟨Q, hQ, ?_⟩
  intro p hp
  obtain ⟨m, hm, he, L, H, hsmall⟩ := hq p hp
  obtain ⟨R, hR, u, hu, V₀, _, _, _, e₀, hg₀⟩ :=
    (Eventually.and (show ∀ᶠ R : ℝ in 𝓝[>] 0, 0 < R from self_mem_nhdsWithin)
      (hsmall 1 zero_lt_one (1 / 2) (by norm_num))).exists
  have hu' : 0 < u := lt_of_lt_of_le (by positivity) hu.1
  refine ⟨m, hm, he, L, H, ?_⟩
  intro η hη δ hδ
  filter_upwards [hsmall η hη δ hδ, Ioo_mem_nhdsGT hu'] with r hr hru
  obtain ⟨s, hs, V, hX, hV, hcount, e, hg⟩ := hr
  refine ⟨s, hs, V, hX, hV, hcount, e, fun j ↦ ⟨hg j, ?_⟩⟩
  obtain ⟨i, hi⟩ := e₀.surjective (e j)
  have hlarge := hg₀ i
  rw [hi] at hlarge
  have hr' := hru.1
  exact (hg j).convex_graph_disk Measure.isClosed_support hlarge le_rfl hR
    (lt_of_lt_of_le (by positivity) hs.1) (hs.2.trans (by linarith [hru.2]))

end LeanGeometry.Ilmanen1995
