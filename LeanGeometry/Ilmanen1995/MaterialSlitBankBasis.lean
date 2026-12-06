module

public import LeanGeometry.Ilmanen1995.MaterialFaceLocalBanks
public import LeanGeometry.Ilmanen1995.MaterialSlitFinalSectorPatches

/-! # Centered radial bases of material slit banks -/

namespace LeanGeometry.Ilmanen1995

open Function Metric Set Topology
open scoped Topology

/-- Truncation at a strictly smaller open radius preserves the angular
sector, including when its successive phases differ by a full period. -/
public theorem slitOpenRadialSector_inter_ball (base : Circle) {s r a b : ℝ} (hsr : s ≤ r) :
    slitOpenRadialSector base r a b ∩ ball (0 : ℂ) s =
      slitOpenRadialSector base s a b := by
  apply subset_antisymm
  · rintro _ ⟨⟨⟨u,t⟩,⟨hu,ht⟩,rfl⟩,hz⟩
    have hus : u < s := by
      simpa only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hu.1,
        Circle.norm_coe, mul_one] using hz
    exact ⟨(u,t),⟨⟨hu.1,hus⟩,ht⟩,rfl⟩
  · rintro _ ⟨⟨u,t⟩,⟨hu,ht⟩,rfl⟩
    refine ⟨⟨(u,t),⟨⟨hu.1,hu.2.trans_le hsr⟩,ht⟩,rfl⟩,?_⟩
    simpa only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hu.1,
      Circle.norm_coe, mul_one] using hu.2

/-- A single material chart and one ordered list of slit directions
describe all centered windows below a fixed radius. The cover condition
identifies the domain at the initial radius only. -/
public structure MaterialSlitRadialBankBasis {M : Type*} [TopologicalSpace M]
    (A : Set M) (x : M) (m : ℕ) where
  chart : OpenPartialHomeomorph ℂ M
  radius : ℝ
  radius_pos : 0 < radius
  source : closedBall (0 : ℂ) radius ⊆ chart.source
  center : chart 0 = x
  nonzero : 0 < m
  base : Circle
  nodes : Fin (m+1) → ℝ
  strictMono_nodes : StrictMono nodes
  first_node : nodes 0 = 0
  last_node : nodes (Fin.last m) = 1
  cover : (⋃ i : Fin m, chart '' slitOpenRadialSector base radius
      (nodes i.castSucc) (nodes i.succ)) = (chart '' ball (0 : ℂ) radius) ∩ A

namespace MaterialSlitRadialBankBasis

variable {M : Type*} [TopologicalSpace M] {A : Set M} {x : M} {m : ℕ}
  (B : MaterialSlitRadialBankBasis A x m)

/-- The actual chart window at radius s. -/
@[expose] public noncomputable def window (s : ℝ) : Set M := B.chart '' ball (0 : ℂ) s

/-- The actual bank with the same angular label at radius s. -/
@[expose] public noncomputable def bank (s : ℝ) (i : Fin m) : Set M :=
  B.chart '' slitOpenRadialSector B.base s (B.nodes i.castSucc) (B.nodes i.succ)

private theorem closedBall_subset_source {s : ℝ} (hs : s ≤ B.radius) :
    closedBall (0 : ℂ) s ⊆ B.chart.source :=
  (closedBall_subset_closedBall hs).trans B.source

private theorem ball_subset_source {s : ℝ} (hs : s ≤ B.radius) :
    ball (0 : ℂ) s ⊆ B.chart.source :=
  ball_subset_closedBall.trans (B.closedBall_subset_source hs)

private theorem sector_subset_source {s : ℝ} (hs : s ≤ B.radius) (i : Fin m) :
    slitOpenRadialSector B.base s (B.nodes i.castSucc) (B.nodes i.succ) ⊆ B.chart.source :=
  (slitOpenRadialSector_subset_ball _ _ _ _).trans (B.ball_subset_source hs)

/-- A smaller window takes the literal intersection with the same
larger bank. In particular no splitting, merger or relabeling occurs. -/
public theorem bank_inter_window {s r : ℝ} (hsr : s ≤ r) (hr : r ≤ B.radius) (i : Fin m) :
    B.bank r i ∩ B.window s = B.bank s i := by
  unfold bank window
  rw [← B.chart.injOn.image_inter (B.sector_subset_source hr i)
    (B.ball_subset_source (hsr.trans hr)), slitOpenRadialSector_inter_ball _ hsr]

/-- At every positive admissible radius the explicit banks partition
the actual domain in that open window. -/
@[expose] public noncomputable def localBanks {s : ℝ} (hs : 0 < s) (hsR : s ≤ B.radius) :
    MaterialFaceLocalBanks A x (Fin m) where
  window := B.window s
  isOpen_window := by
    exact B.chart.isOpen_image_of_subset_source isOpen_ball (B.ball_subset_source hsR)
  mem_window := ⟨0, mem_ball_self hs, B.center⟩
  bank := B.bank s
  open_bank i := by
    exact B.chart.isOpen_image_of_subset_source
      (isOpen_slitOpenRadialSector B.nonzero B.nodes B.strictMono_nodes B.first_node B.last_node
        B.base hs i)
      (B.sector_subset_source hsR i)
  connected_bank i := by
    exact (isConnected_slitOpenRadialSector B.base hs
      (B.strictMono_nodes Fin.castSucc_lt_succ)).image B.chart
      (B.chart.continuousOn.mono (B.sector_subset_source hsR i))
  disjoint_bank := by
    intro i j hij
    have hDis := pairwise_disjoint_slitOpenRadialSector B.nonzero B.nodes B.strictMono_nodes
      B.first_node B.last_node B.base hs hij
    apply disjoint_left.mpr
    rintro y ⟨z,hz,rfl⟩ ⟨w,hw,hEq⟩
    have hwz := B.chart.injOn (B.sector_subset_source hsR j hw)
      (B.sector_subset_source hsR i hz) hEq
    exact disjoint_left.mp hDis hz (hwz ▸ hw)
  union_bank := by
    calc
      (⋃ i, B.bank s i) = (⋃ i, B.bank B.radius i ∩ B.window s) :=
        iUnion_congr fun i ↦ (B.bank_inter_window hsR le_rfl i).symm
      _ = ((⋃ i, B.bank B.radius i) ∩ B.window s) := (iUnion_inter _ _).symm
      _ = (B.window B.radius ∩ A) ∩ B.window s := congrArg (· ∩ B.window s) B.cover
      _ = B.window s ∩ A := by
        have hSub : B.window s ⊆ B.window B.radius := image_mono (ball_subset_ball hsR)
        calc
          (B.window B.radius ∩ A) ∩ B.window s =
              (B.window s ∩ B.window B.radius) ∩ A := by ac_rfl
          _ = B.window s ∩ A := by rw [inter_eq_left.mpr hSub]

/-- Full material closures are the corresponding compact sector images. -/
public theorem closure_bank [T2Space M] {s : ℝ} (hs : 0 < s) (hsR : s ≤ B.radius) (i : Fin m) :
    closure (B.bank s i) =
      B.chart '' slitClosedRadialSector B.base s (B.nodes i.castSucc) (B.nodes i.succ) :=
  closure_image_slitOpenRadialSector B.chart B.base hs (B.strictMono_nodes Fin.castSucc_lt_succ)
    (B.closedBall_subset_source hsR)

/-- Closed sectors also restrict exactly, using the smaller closed ball. -/
public theorem closure_bank_inter_closedBall [T2Space M] {s r : ℝ}
    (hs : 0 < s) (hsr : s ≤ r) (hr : r ≤ B.radius) (i : Fin m) :
    closure (B.bank r i) ∩ (B.chart '' closedBall (0 : ℂ) s) = closure (B.bank s i) := by
  rw [B.closure_bank (hs.trans_le hsr) hr, B.closure_bank hs (hsr.trans hr)]
  rw [← B.chart.injOn.image_inter
    ((slitClosedRadialSector_subset_closedBall _ _ _ _).trans (B.closedBall_subset_source hr))
    (B.closedBall_subset_source (hsr.trans hr))]
  unfold slitClosedRadialSector
  rw [slitRadialRays_inter_closedBall _ hsr]

/-- Every bank of every positive admissible radius approaches the point
that was marked in the material surface. -/
public theorem mem_closure_bank [T2Space M] {s : ℝ}
    (hs : 0 < s) (hsR : s ≤ B.radius) (i : Fin m) : x ∈ closure (B.bank s i) := by
  rw [B.closure_bank hs hsR i]
  refine ⟨0, ?_, B.center⟩
  refine ⟨(0, (B.nodes i.castSucc : AddCircle (1 : ℝ))), ⟨⟨le_rfl,hs.le⟩,?_⟩,zero_smul _ _⟩
  exact ⟨B.nodes i.castSucc, ⟨le_rfl,(B.strictMono_nodes Fin.castSucc_lt_succ).le⟩,rfl⟩

/-- The admissible radii are cofinal at the material center, even with
the entire closed window required to lie in the prescribed neighborhood. -/
public theorem exists_closed_window_subset (W : Set M) (hW : IsOpen W) (hx : x ∈ W) :
    ∃ s : ℝ, 0 < s ∧ s ≤ B.radius ∧ B.chart '' closedBall (0 : ℂ) s ⊆ W := by
  have h0 := B.source (mem_closedBall_self B.radius_pos.le)
  have hp : B.chart ⁻¹' W ∈ 𝓝 (0 : ℂ) :=
    (B.chart.continuousAt h0).preimage_mem_nhds (hW.mem_nhds (B.center.symm ▸ hx))
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hp
  let s := min B.radius (δ/2)
  have hs : 0 < s := lt_min B.radius_pos (half_pos hδ)
  have hsd : s < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  exact ⟨s,hs,min_le_left _ _,image_subset_iff.mpr ((closedBall_subset_ball hsd).trans hBall)⟩

/-- An arbitrarily small open material window uses the original bank
labels, and the intersections with the original banks stay connected. -/
public theorem exists_restriction_in_neighborhood (W : Set M) (hW : IsOpen W) (hx : x ∈ W) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∩ B.window B.radius ∧
      ∀ i : Fin m, IsConnected (V ∩ B.bank B.radius i) := by
  obtain ⟨s,hs,hsR,hSmall⟩ := B.exists_closed_window_subset W hW hx
  let L := B.localBanks hs hsR
  refine ⟨L.window,L.isOpen_window,L.mem_window,?_,?_⟩
  · exact subset_inter ((image_mono ball_subset_closedBall).trans hSmall)
      (image_mono (ball_subset_ball hsR))
  · intro i
    change IsConnected (B.window s ∩ B.bank B.radius i)
    rw [inter_comm, B.bank_inter_window hsR le_rfl]
    exact L.connected_bank i

end MaterialSlitRadialBankBasis

end LeanGeometry.Ilmanen1995
