module

public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! # Upper bounds from a maximum principle on thin tubes

Use a projection u whose vertex fibre avoids singularities on the
boundary of a compact neighborhood K. On the regular locus in K assume
that each point admits a nonnegative penalty Q vanishing there. Zeros
of Q must be regular points of the same u-fibre. A maximum principle
for P − A Q for arbitrary A then bounds P near the vertex. No value
of P on the singular locus enters the proof.
-/

public section
namespace LeanGeometry.Kahler

open Filter Set Topology

variable {Y : Type*} [TopologicalSpace Y] {K R : Set Y} {P : Y → ℝ}

private theorem small_sublevel (hk : IsCompact K) {W : Set Y} (hw : IsOpen W)
    {Q : Y → ℝ} (hc : Continuous Q) (hn : ∀ y, 0 ≤ Q y)
    (hz : ∀ y ∈ K, Q y = 0 → y ∈ W) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ K, Q y ≤ ε → y ∈ W := by
  by_cases h : (K \ W).Nonempty
  · obtain ⟨z,hz',hm⟩ := (hk.diff hw).exists_isMinOn h hc.continuousOn
    have hp : 0 < Q z := (hn z).lt_of_ne (fun e ↦ hz'.2 (hz z hz'.1 e.symm))
    refine ⟨Q z / 2,half_pos hp,?_⟩
    intro y hy hle
    by_contra hw'
    exact (not_lt.mpr (hm (show y ∈ K \ W from ⟨hy,hw'⟩))) (hle.trans_lt (half_lt_self hp))
  exact ⟨1,zero_lt_one,fun y hy _ ↦ by_contra fun hn' ↦ h ⟨y,hy,hn'⟩⟩

private theorem le_of_penalty (hk : IsCompact K) (hp : ContinuousOn P (K ∩ R))
    {W : Set Y} (hw : IsOpen W) (hwr : W ⊆ R)
    {x : Y} (hx : x ∈ K) {Q : Y → ℝ} (hc : Continuous Q) (hn : ∀ y, 0 ≤ Q y)
    (hq : Q x = 0) (hz : ∀ y ∈ K, Q y = 0 → y ∈ W)
    (hmax : ∀ A : ℝ, ∀ y ∈ interior K ∩ R, ¬IsLocalMax (fun z ↦ P z - A * Q z) y)
    {D : ℝ} (hd : ∀ y ∈ K \ interior K, y ∈ W → P y ≤ D) : P x ≤ D := by
  obtain ⟨ε,he,ht⟩ := small_sublevel hk hw hc hn hz
  let T := K ∩ {y | Q y ≤ ε}
  have hT : IsCompact T := hk.inter_right (isClosed_le hc continuous_const)
  have hxT : x ∈ T := ⟨hx, hq.trans_le he.le⟩
  have hp' : ContinuousOn P T := hp.mono (fun y hy ↦ ⟨hy.1, hwr (ht y hy.1 hy.2)⟩)
  obtain ⟨B,hB⟩ := hT.bddAbove_image hp'
  have hbx : P x ≤ B := hB (mem_image_of_mem _ hxT)
  let A := (B - P x + 1) / ε
  have hA : 0 ≤ A := div_nonneg (by linarith) he.le
  obtain ⟨y,hy,hm⟩ := hT.exists_isMaxOn ⟨x,hxT⟩
    (hp'.sub (continuousOn_const (c := A) |>.mul hc.continuousOn))
  have hxy : P x ≤ P y - A * Q y := by
    have h : P x - A * Q x ≤ P y - A * Q y := hm hxT
    simpa only [hq,mul_zero,sub_zero] using h
  have hyW := ht y hy.1 hy.2
  have hylt : Q y < ε := by
    have hby : P y ≤ B := hB (mem_image_of_mem _ hy)
    have heq : A * ε = B - P x + 1 := div_mul_cancel₀ _ he.ne'
    by_contra! hle
    linarith only [hby, heq, hxy, mul_le_mul_of_nonneg_left hle hA]
  have hny : y ∉ interior K := by
    intro hi
    apply hmax A y ⟨hi,hwr hyW⟩
    exact hm.isLocalMax (inter_mem (mem_interior_iff_mem_nhds.mp hi)
      (hc.continuousAt.eventually (gt_mem_nhds hylt) |>.mono fun z h ↦ le_of_lt h))
  exact hxy.trans ((sub_le_self _ (mul_nonneg hA (hn y))).trans (hd y ⟨hy.1,hny⟩ hyW))

/-- A single bound on an ambient neighborhood follows from the maximum
principle for penalties and separation on the boundary alone. -/
theorem boundedAbove_of_fiber_maximum {Z : Type*} [TopologicalSpace Z] [T3Space Z]
    (hk : IsCompact K) {o : Y} (ho : K ∈ 𝓝 o) (hr : IsOpen R)
    {u : Y → Z} (hu : Continuous u)
    (hsep : ∀ y ∈ K \ interior K, u y = u o → y ∈ R)
    (hp : ContinuousOn P (K ∩ R))
    (hpen : ∀ x ∈ K ∩ R, ∃ Q : Y → ℝ, Continuous Q ∧ (∀ y, 0 ≤ Q y) ∧ Q x = 0 ∧
      (∀ y ∈ K, Q y = 0 → y ∈ R ∧ u y = u x) ∧
      ∀ A : ℝ, ∀ y ∈ interior K ∩ R, ¬IsLocalMax (fun z ↦ P z - A * Q z) y) :
    ∃ D : ℝ, ∀ᶠ y in 𝓝 o, y ∈ R → P y ≤ D := by
  let B := K \ interior K
  have hb : IsCompact B := hk.diff isOpen_interior
  have hn : u o ∉ u '' (B \ R) := by
    rintro ⟨y,hy,he⟩
    exact hy.2 (hsep y hy.1 he)
  obtain ⟨U,hU,hc,hs⟩ := exists_mem_nhds_isClosed_subset
    (((hb.diff hr).image hu).isClosed.isOpen_compl.mem_nhds hn)
  have hsub : B ∩ u ⁻¹' U ⊆ K ∩ R := by
    intro y hy
    exact ⟨hy.1.1, by_contra fun h ↦ hs hy.2 ⟨y,⟨hy.1,h⟩,rfl⟩⟩
  obtain ⟨D,hD⟩ := (hb.inter_right (hc.preimage hu)).bddAbove_image (hp.mono hsub)
  refine ⟨D,?_⟩
  filter_upwards [ho,hu.continuousAt (interior_mem_nhds.mpr hU)] with x hx hux
  intro hxr
  obtain ⟨Q,hQ,hn,hxQ,hz,hm⟩ := hpen x ⟨hx,hxr⟩
  refine le_of_penalty (W := R ∩ u ⁻¹' interior U) hk hp (hr.inter (isOpen_interior.preimage hu)) inter_subset_left
    hx hQ hn hxQ ?_ hm ?_
  · intro y hy he
    obtain ⟨hyr,hey⟩ := hz y hy he
    exact ⟨hyr,show u y ∈ interior U by rw [hey]; exact hux⟩
  · intro y hy hw
    exact hD ⟨y,⟨hy,show u y ∈ U from interior_subset hw.2⟩,rfl⟩

end LeanGeometry.Kahler
