module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Inscribed chords in smooth longitudinal coordinates -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Set Topology
open scoped ContDiff Topology

private theorem contDiffAt_apply_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} (hγ : ContDiff ℝ 1 γ) {W : Set E} (hW : IsOpen W)
    {q : E → ℝ} (hq : ContDiffOn ℝ 1 q W) {x : ℝ} (hx : γ x ∈ W)
    (hCore : q ∘ γ =ᶠ[𝓝 x] id) :
    (fun p : E × ℝ ↦ fderiv ℝ q p.1 (deriv γ p.2)) ⁻¹' Ioi (0 : ℝ) ∈ 𝓝 (γ x,x) := by
  have hq' := (hq (γ x) hx).contDiffAt (hW.mem_nhds hx)
  have hFst : ContinuousAt (@Prod.fst E ℝ) (γ x,x) := continuousAt_fst
  have hSnd : ContinuousAt (@Prod.snd E ℝ) (γ x,x) := continuousAt_snd
  have hγ' : ContinuousAt (deriv γ) x := (hγ.continuous_deriv (by norm_num)).continuousAt
  have hFD : ContinuousAt ((fderiv ℝ q) ∘ @Prod.fst E ℝ) (γ x,x) :=
    ContinuousAt.comp_of_eq (hq'.continuousAt_fderiv one_ne_zero) hFst rfl
  have hGD : ContinuousAt ((deriv γ) ∘ @Prod.snd E ℝ) (γ x,x) :=
    ContinuousAt.comp_of_eq hγ' hSnd rfl
  have hL : ContinuousAt (fun p : E × ℝ ↦ fderiv ℝ q p.1 (deriv γ p.2)) (γ x,x) :=
    hFD.clm_apply hGD
  have hDer := hq'.differentiableAt_one.hasFDerivAt.comp_hasDerivAt x
    (hγ.differentiable (by norm_num) x).hasDerivAt
  have hOne : fderiv ℝ q (γ x) (deriv γ x) = 1 :=
    hDer.deriv.symm.trans (hCore.deriv_eq.trans (deriv_id x))
  exact hL.preimage_mem_nhds (Ioi_mem_nhds (by simpa only [hOne] using (zero_lt_one : (0 : ℝ) < 1)))

/-- In a smooth local longitudinal coordinate, sufficiently short
chords are strictly increasing in that coordinate and recover the exact
closed parameter interval. The positivity is deduced for the actual
secant from the derivative along the original curve. -/
public theorem exists_longitudinal_chord_neighborhood
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} (hγ : ContDiff ℝ 1 γ) {W : Set E} (hW : IsOpen W)
    {q : E → ℝ} (hq : ContDiffOn ℝ 1 q W) {x : ℝ} (hx : γ x ∈ W)
    (hCore : q ∘ γ =ᶠ[𝓝 x] id) :
    ∃ d : ℝ, 0 < d ∧ ∀ a ∈ Metric.ball x d, ∀ b ∈ Metric.ball x d, a < b →
      let l := lineMap (γ a) (γ b)
      MapsTo l (Icc (0 : ℝ) 1) W ∧
        StrictMonoOn (q ∘ l) (Icc (0 : ℝ) 1) ∧
        q (γ a) = a ∧ q (γ b) = b ∧
        (q ∘ l) '' Icc (0 : ℝ) 1 = Icc a b := by
  have hPos := contDiffAt_apply_deriv hγ hW hq hx hCore
  rw [nhds_prod_eq,Filter.mem_prod_iff] at hPos
  obtain ⟨Y,hY,S,hS,hYS⟩ := hPos
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (inter_mem hY (hW.mem_nhds hx))
  have hN : (γ ⁻¹' Metric.ball (γ x) r) ∩ (S ∩ {t | q (γ t) = t}) ∈ 𝓝 x :=
    inter_mem (hγ.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (γ x) hr))
      (inter_mem hS hCore)
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨d,hd,fun a ha b hb hab ↦ ?_⟩
  intro l
  have hSeg : MapsTo l (Icc (0 : ℝ) 1) (Metric.ball (γ x) r) := by
    intro t ht
    exact (convex_ball (γ x) r).segment_subset (hD ha).1 (hD hb).1
      (lineMap_mem_segment ℝ _ _ ht)
  have hMap : MapsTo l (Icc (0 : ℝ) 1) W := fun t ht ↦ (hB (hSeg ht)).2
  have hI : Icc a b ⊆ Metric.ball x d := by
    rw [Real.ball_eq_Ioo] at ha hb ⊢
    exact fun t ht ↦ ⟨ha.1.trans_le ht.1,ht.2.trans_lt hb.2⟩
  have hC : ContinuousOn (q ∘ l) (Icc (0 : ℝ) 1) :=
    hq.continuousOn.comp (lineMap_continuous.continuousOn) hMap
  have hMono : StrictMonoOn (q ∘ l) (Icc (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hC
    intro t ht
    have htW := hMap (interior_subset ht)
    let L := fderiv ℝ q (l t)
    have hLocal : StrictMonoOn (L ∘ γ) (Icc a b) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (L.continuous.comp hγ.continuous).continuousOn
      intro u hu
      have huS := (hD (hI (interior_subset hu))).2.1
      have htY := (hB (hSeg (interior_subset ht))).1
      have hDer := L.hasFDerivAt.comp_hasDerivAt u (hγ.differentiable (by norm_num) u).hasDerivAt
      rw [hDer.deriv]
      exact hYS (show (l t,u) ∈ Y ×ˢ S from ⟨htY,huS⟩)
    have hLpos := sub_pos.mpr (hLocal (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab)
    have hqD := ((hq (l t) htW).contDiffAt (hW.mem_nhds htW)).differentiableAt_one
    rw [(hqD.hasFDerivAt.comp_hasDerivAt t hasDerivAt_lineMap).deriv]
    exact L.map_sub (γ b) (γ a) ▸ hLpos
  have ha' : q (γ a) = a := (hD ha).2.2
  have hb' : q (γ b) = b := (hD hb).2.2
  refine ⟨hMap,hMono,ha',hb',?_⟩
  rw [hC.image_Icc_of_monotoneOn zero_le_one hMono.monotoneOn]
  simp only [Function.comp_apply, l, lineMap_apply_zero,lineMap_apply_one,ha',hb']

/-- Smooth longitudinal lifts along a compact curve supply a single
mesh-width bound for all of its actual inscribed chords. The
circle-valued projection sends each chord onto its original arc. -/
public theorem exists_uniform_longitudinal_chord_mesh
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} (hγ : ContDiff ℝ 1 γ) {U : Set E} (ρ : E → AddCircle (1 : ℝ))
    (hCharts : ∀ x ∈ Icc (0 : ℝ) 1, ∃ (W : Set E) (q : E → ℝ), IsOpen W ∧
      γ x ∈ W ∧ W ⊆ U ∧ ContDiffOn ℝ 1 q W ∧
      EqOn (fun y ↦ (q y : AddCircle (1 : ℝ))) ρ W ∧ q ∘ γ =ᶠ[𝓝 x] id) :
    ∃ d : ℝ, 0 < d ∧ ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a < b → b-a < d →
      let l := lineMap (γ a) (γ b)
      ∃ q : E → ℝ, MapsTo l (Icc (0 : ℝ) 1) U ∧
        EqOn (fun t ↦ (q (l t) : AddCircle (1 : ℝ))) (ρ ∘ l) (Icc 0 1) ∧
        StrictMonoOn (q ∘ l) (Icc (0 : ℝ) 1) ∧
        q (γ a) = a ∧ q (γ b) = b ∧
        (q ∘ l) '' Icc (0 : ℝ) 1 = Icc a b := by
  choose W q hW hxW hWU hq hLift hCore using fun x : Icc (0 : ℝ) 1 ↦ hCharts x.val x.property
  choose r hr hLocal using fun x : Icc (0 : ℝ) 1 ↦
    exists_longitudinal_chord_neighborhood hγ (hW x) (hq x) (hxW x) (hCore x)
  let V (x : Icc (0 : ℝ) 1) := Metric.ball x.val (r x)
  have hCover : Icc (0 : ℝ) 1 ⊆ ⋃ x, V x :=
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hr ⟨x,hx⟩)⟩
  obtain ⟨d,hd,hδ⟩ := lebesgue_number_lemma_of_metric isCompact_Icc (fun _ ↦ Metric.isOpen_ball) hCover
  refine ⟨d,hd,fun a ha b _ hab hWidth ↦ ?_⟩
  obtain ⟨x,hx⟩ := hδ a ha
  have haV := hx (Metric.mem_ball_self hd)
  have hbV := hx (Metric.mem_ball.mpr (by rwa [Real.dist_eq, abs_of_pos (sub_pos.mpr hab)]))
  obtain ⟨hMap,hMono,ha',hb',hImage⟩ := hLocal x a haV b hbV hab
  refine ⟨q x,hMap.mono_right (hWU x),fun t ht ↦ hLift x (hMap ht),hMono,ha',hb',hImage⟩

private theorem addCircleOne_coe_eq_cases {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (h : (a : AddCircle (1 : ℝ)) = b) :
    a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  have hinj {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
      (hh : (s : AddCircle (1 : ℝ)) = t) : s = t :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (by simpa only [zero_add] using hs)
      (by simpa only [zero_add] using ht)).mp hh
  rcases ha.2.eq_or_lt with ha₁ | ha₁ <;> rcases hb.2.eq_or_lt with hb₁ | hb₁
  · exact .inl (ha₁.trans hb₁.symm)
  · right
    right
    refine ⟨ha₁,hinj ⟨hb.1,hb₁⟩ ⟨le_rfl,zero_lt_one⟩ ?_⟩
    simpa only [ha₁,AddCircle.coe_period,AddCircle.coe_zero] using h.symm
  · right
    left
    refine ⟨hinj ⟨ha.1,ha₁⟩ ⟨le_rfl,zero_lt_one⟩ ?_,hb₁⟩
    simpa only [hb₁,AddCircle.coe_period,AddCircle.coe_zero] using h
  · exact .inl (hinj ⟨ha.1,ha₁⟩ ⟨hb.1,hb₁⟩ h)

private theorem unitMesh_interval_cover {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx : x ∈ Icc 0 1) :
    ∃ i : Fin N, x ∈ Icc ((i.val : ℝ) / N) ((i.val + 1 : ℝ) / N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rcases hx.2.eq_or_lt with rfl | hx₁
  · refine ⟨⟨N-1,by omega⟩,?_⟩
    have hsucc : N - 1 + 1 = N := by omega
    have hCast : ((N-1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast hsucc
    change ((N-1 : ℕ) : ℝ) / N ≤ 1 ∧ 1 ≤ (((N-1 : ℕ) : ℝ) + 1) / N
    refine ⟨(div_le_iff₀ hNr).mpr ?_, (le_div_iff₀ hNr).mpr ?_⟩
    · rw [one_mul]
      exact_mod_cast Nat.sub_le N 1
    · rw [one_mul,hCast]
  · let k := ⌊x * N⌋₊
    have hk : k < N := (Nat.floor_lt (mul_nonneg hx.1 hNr.le)).mpr
      (by simpa only [one_mul] using mul_lt_mul_of_pos_right hx₁ hNr)
    refine ⟨⟨k,hk⟩,(div_le_iff₀ hNr).mpr (Nat.floor_le (mul_nonneg hx.1 hNr.le)),?_⟩
    exact (le_div_iff₀ hNr).mpr (Nat.lt_floor_add_one (x * N)).le

/-- The straight chords of a sufficiently fine closed mesh form a
simple polygon when each short chord reads its own parameter interval
monotonically in a single continuous circle coordinate. This polygon
assembly uses the chord readouts and also applies at corners. -/
public theorem exists_uniform_mesh_simple_inscribed_polygon_of_chord_mesh_with_phases
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} (hClosed : γ 0 = γ 1)
    {U : Set E} (ρ : E → AddCircle (1 : ℝ)) (hρ : ContinuousOn ρ U)
    (hSmall : ∃ d : ℝ, 0 < d ∧ ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      a < b → b-a < d →
      let l := lineMap (γ a) (γ b)
      ∃ q : E → ℝ, MapsTo l (Icc (0 : ℝ) 1) U ∧
        EqOn (fun t ↦ (q (l t) : AddCircle (1 : ℝ))) (ρ ∘ l) (Icc 0 1) ∧
        StrictMonoOn (q ∘ l) (Icc (0 : ℝ) 1) ∧
        q (γ a) = a ∧ q (γ b) = b ∧
        (q ∘ l) '' Icc (0 : ℝ) 1 = Icc a b) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀,
      let node := fun k : ℕ ↦ (k : ℝ) / (N : ℝ)
      let edge := fun i : Fin N ↦ segment ℝ (γ (node i.val)) (γ (node (i.val + 1)))
      let P := ⋃ i, edge i
      P ⊆ U ∧
      (∀ i j : Fin N, i ≠ j → edge i ∩ edge j =
        {γ (node i.val),γ (node (i.val+1))} ∩ {γ (node j.val),γ (node (j.val+1))}) ∧
      (∃ e : P ≃ₜ AddCircle (1 : ℝ), ∀ z : P, e z = ρ z.val) ∧
      ∀ i : Fin N,
        let l := lineMap (γ (node i.val)) (γ (node (i.val+1)))
        ∃ q : ℝ → ℝ,
          StrictMonoOn q (Icc 0 1) ∧ q 0 = node i.val ∧ q 1 = node (i.val+1) ∧
          q '' Icc 0 1 = Icc (node i.val) (node (i.val+1)) ∧
          EqOn (fun t ↦ (q t : AddCircle (1 : ℝ))) (ρ ∘ l) (Icc 0 1) := by
  obtain ⟨d,hd,hMesh⟩ := hSmall
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hd
  refine ⟨m + 3,by omega,fun N hN ↦ ?_⟩
  intro node edge P
  have hNp : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNp
  have hStep : 1 / (N : ℝ) < d := by
    have hcmp : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show m + 1 ≤ N by omega)
    exact (one_div_le_one_div_of_le (by positivity : 0 < (m : ℝ) + 1) hcmp).trans_lt hm
  have hNode : StrictMono node := by
    intro i j hij
    exact div_lt_div_of_pos_right (by exact_mod_cast hij) hNr
  have hZero : node 0 = 0 := by simp [node]
  have hOne : node N = 1 := div_self hNr.ne'
  have hNodeMem (i : ℕ) (hi : i ≤ N) : node i ∈ Icc 0 1 :=
    ⟨hZero ▸ hNode.monotone (Nat.zero_le i),hOne ▸ hNode.monotone hi⟩
  let l (i : Fin N) : ℝ → E := lineMap (γ (node i.val)) (γ (node (i.val+1)))
  have hEdge (i : Fin N) : edge i = l i '' Icc (0 : ℝ) 1 := segment_eq_image_lineMap _ _ _
  have hEach (i : Fin N) := hMesh (node i.val) (hNodeMem i.val i.isLt.le) (node (i.val+1))
    (hNodeMem (i.val+1) i.isLt) (hNode (Nat.lt_succ_self i.val))
    (by change ((i.val+1 : ℕ) : ℝ) / (N : ℝ) - (i.val : ℝ) / (N : ℝ) < d
        rw [Nat.cast_add,Nat.cast_one,← sub_div,add_sub_cancel_left]
        exact hStep)
  choose q hMap hProj hMono hA hB hImage using hEach
  have hPU : P ⊆ U := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rw [hEdge] at hi
    obtain ⟨t,ht,rfl⟩ := hi
    exact hMap i ht
  have hM (i : Fin N) {t : ℝ} (ht : t ∈ Icc 0 1) :
      q i (l i t) ∈ Icc (node i.val) (node (i.val+1)) :=
    hImage i ▸ mem_image_of_mem (q i ∘ l i) ht
  have hLift (i : Fin N) {t : ℝ} (ht : t ∈ Icc 0 1) : q i (l i t) ∈ Icc 0 1 :=
    ⟨(hNodeMem i.val i.isLt.le).1.trans (hM i ht).1,
      (hM i ht).2.trans (hNodeMem (i.val+1) i.isLt).2⟩
  have hEndL (i : Fin N) {t : ℝ} (ht : t ∈ Icc 0 1) (h : q i (l i t) = node i.val) :
      l i t = γ (node i.val) := by
    have h0 : q i (l i 0) = node i.val := by simpa [l] using hA i
    rw [(hMono i).injOn ht (left_mem_Icc.mpr zero_le_one) (h.trans h0.symm)]
    exact lineMap_apply_zero _ _
  have hEndR (i : Fin N) {t : ℝ} (ht : t ∈ Icc 0 1) (h : q i (l i t) = node (i.val+1)) :
      l i t = γ (node (i.val+1)) := by
    have h1 : q i (l i 1) = node (i.val+1) := by simpa [l] using hB i
    rw [(hMono i).injOn ht (right_mem_Icc.mpr zero_le_one) (h.trans h1.symm)]
    exact lineMap_apply_one _ _
  have hAt0 (i : Fin N) {t : ℝ} (ht : t ∈ Icc 0 1) (h : q i (l i t) = 0) :
      l i t = γ 0 ∧ l i t ∈ ({γ (node i.val),γ (node (i.val+1))} : Set E) := by
    have heq : q i (l i t) = node i.val :=
      h.trans ((hNodeMem i.val i.isLt.le).1.antisymm ((hM i ht).1.trans_eq h))
    exact ⟨(hEndL i ht heq).trans (congrArg γ (heq.symm.trans h)),
      mem_insert_iff.mpr (Or.inl (hEndL i ht heq))⟩
  have hAt1 (i : Fin N) {t : ℝ} (ht : t ∈ Icc 0 1) (h : q i (l i t) = 1) :
      l i t = γ 1 ∧ l i t ∈ ({γ (node i.val),γ (node (i.val+1))} : Set E) := by
    have heq : q i (l i t) = node (i.val+1) :=
      (hM i ht).2.antisymm ((hNodeMem (i.val+1) i.isLt).2.trans_eq h.symm)
    exact ⟨(hEndR i ht heq).trans (congrArg γ (heq.symm.trans h)),
      mem_insert_of_mem _ (mem_singleton_iff.mpr (hEndR i ht heq))⟩
  have hOrder (i j : Fin N) (hij : i < j) {s t : ℝ}
      (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (h : q i (l i s) = q j (l j t)) :
      q i (l i s) = node (i.val+1) ∧ q j (l j t) = node j.val := by
    have hle : node (i.val+1) ≤ node j.val := hNode.monotone hij
    exact ⟨((hM i hs).2.antisymm (hle.trans ((hM j ht).1.trans_eq h.symm))),
      ((hM j ht).1.antisymm (h.symm.le.trans ((hM i hs).2.trans hle))).symm⟩
  have hDistinct (i j : Fin N) (hij : i ≠ j) {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
      (h : ρ (l i s) = ρ (l j t)) :
      l i s = l j t ∧
      l i s ∈ ({γ (node i.val),γ (node (i.val+1))} : Set E) ∧
      l j t ∈ ({γ (node j.val),γ (node (j.val+1))} : Set E) := by
    have hQ : (q i (l i s) : AddCircle (1 : ℝ)) = q j (l j t) :=
      (hProj i hs).trans (h.trans (hProj j ht).symm)
    rcases addCircleOne_coe_eq_cases (hLift i hs) (hLift j ht) hQ with hSame | hSeam | hSeam
    · rcases lt_or_gt_of_ne hij with hij | hji
      · obtain ⟨hle,hle'⟩ := hOrder i j hij hs ht hSame
        have hEq : node (i.val+1) = node j.val := hle.symm.trans (hSame.trans hle')
        exact ⟨(hEndR i hs hle).trans (congrArg γ hEq |>.trans (hEndL j ht hle').symm),
          mem_insert_of_mem _ (mem_singleton_iff.mpr (hEndR i hs hle)),
          mem_insert_iff.mpr (Or.inl (hEndL j ht hle'))⟩
      · obtain ⟨hle,hle'⟩ := hOrder j i hji ht hs hSame.symm
        have hEq : node (j.val+1) = node i.val := hle.symm.trans (hSame.symm.trans hle')
        exact ⟨((hEndR j ht hle).trans (congrArg γ hEq |>.trans (hEndL i hs hle').symm)).symm,
          mem_insert_iff.mpr (Or.inl (hEndL i hs hle')),
          mem_insert_of_mem _ (mem_singleton_iff.mpr (hEndR j ht hle))⟩
    · have hi := hAt0 i hs hSeam.1
      have hj := hAt1 j ht hSeam.2
      exact ⟨hi.1.trans (hClosed.trans hj.1.symm),hi.2,hj.2⟩
    · have hi := hAt1 i hs hSeam.1
      have hj := hAt0 j ht hSeam.2
      exact ⟨hi.1.trans (hClosed.symm.trans hj.1.symm),hi.2,hj.2⟩
  refine ⟨hPU,fun i j hij ↦ subset_antisymm ?_ ?_,?_,?_⟩
  · rintro z ⟨hi,hj⟩
    rw [hEdge] at hi hj
    obtain ⟨s,hs,rfl⟩ := hi
    obtain ⟨t,ht,hEq⟩ := hj
    have hMeet := (hDistinct i j hij hs ht (congrArg ρ hEq.symm)).2
    exact ⟨hMeet.1,hEq ▸ hMeet.2⟩
  · rintro z ⟨hi,hj⟩
    have hs (k : Fin N) : ({γ (node k.val),γ (node (k.val+1))} : Set E) ⊆ edge k := by
      intro y hy
      rcases mem_insert_iff.mp hy with rfl | hy
      · exact left_mem_segment _ _ _
      · rw [mem_singleton_iff.mp hy]
        exact right_mem_segment _ _ _
    exact ⟨hs i hi,hs j hj⟩
  · let g (z : P) := ρ z.val
    have hInj : Injective g := by
      intro z w heq
      obtain ⟨i,hi⟩ := mem_iUnion.mp z.property
      obtain ⟨j,hj⟩ := mem_iUnion.mp w.property
      rw [hEdge] at hi hj
      obtain ⟨s,hs,hsz⟩ := hi
      obtain ⟨t,ht,htw⟩ := hj
      have hEq : ρ (l i s) = ρ (l j t) := hsz.symm ▸ htw.symm ▸ heq
      apply Subtype.ext
      rw [← hsz, ← htw]
      by_cases hij : i = j
      · subst j
        have hQ : (q i (l i s) : AddCircle (1 : ℝ)) = q i (l i t) :=
          (hProj i hs).trans (hEq.trans (hProj i ht).symm)
        have hs1 : q i (l i s) ∈ Icc (node i.val) (node (i.val+1)) := hM i hs
        have ht1 : q i (l i t) ∈ Icc (node i.val) (node (i.val+1)) := hM i ht
        have hh : q i (l i s) = q i (l i t) := by
          rcases addCircleOne_coe_eq_cases (hLift i hs) (hLift i ht) hQ with hEq' | hSeam | hSeam
          · exact hEq'
          · have hWidth := hNode (Nat.lt_succ_self (n := i.val))
            have hLow : node i.val = 0 := (hs1.1.trans_eq hSeam.1).antisymm (hNodeMem _ i.isLt.le).1
            have hHigh : node (i.val+1) = 1 :=
              (hNodeMem _ i.isLt).2.antisymm (hSeam.2.symm.trans_le ht1.2)
            have hi0 : i.val = 0 := hNode.injective (hLow.trans hZero.symm)
            have hi1 : i.val+1 = N := hNode.injective (hHigh.trans hOne.symm)
            omega
          · have hLow : node i.val = 0 := (ht1.1.trans_eq hSeam.2).antisymm (hNodeMem _ i.isLt.le).1
            have hHigh : node (i.val+1) = 1 :=
              (hNodeMem _ i.isLt).2.antisymm (hSeam.1.symm.trans_le hs1.2)
            have hi0 : i.val = 0 := hNode.injective (hLow.trans hZero.symm)
            have hi1 : i.val+1 = N := hNode.injective (hHigh.trans hOne.symm)
            omega
        exact congrArg (l i) ((hMono i).injOn hs ht hh)
      · exact (hDistinct i j hij hs ht hEq).1
    have hSurj : Surjective g := by
      intro y
      have hy : y ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Icc 0 1 := by
        rw [show ((↑) : ℝ → AddCircle (1 : ℝ)) '' Icc 0 1 = univ from
          by simpa using (AddCircle.coe_image_Icc_eq (p := (1 : ℝ)) (0 : ℝ))]
        exact mem_univ _
      obtain ⟨t,ht,rfl⟩ := hy
      obtain ⟨i,hi⟩ := unitMesh_interval_cover hNp ht
      have hti : t ∈ Icc (node i.val) (node (i.val+1)) := by
        simpa only [node,Nat.cast_add,Nat.cast_one] using hi
      rw [← hImage i] at hti
      obtain ⟨s,hs,heq⟩ := hti
      refine ⟨⟨l i s,mem_iUnion.mpr ⟨i,(hEdge i).symm ▸ mem_image_of_mem (l i) hs⟩⟩,?_⟩
      exact (hProj i hs).symm.trans (congrArg ((↑) : ℝ → AddCircle (1 : ℝ)) heq)
    have hCompact (i : Fin N) : IsCompact (edge i) := by
      rw [hEdge i]
      exact isCompact_Icc.image lineMap_continuous
    let : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_iUnion hCompact)
    let : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let e : P ≃ AddCircle (1 : ℝ) := Equiv.ofBijective g ⟨hInj,hSurj⟩
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) (hρ.mono hPU).domRestrict,fun _ ↦ rfl⟩

  · intro i
    refine ⟨q i ∘ l i,hMono i,?_,?_,hImage i,hProj i⟩
    · simpa [l] using hA i
    · simpa [l] using hB i

public theorem exists_uniform_mesh_simple_inscribed_polygon_of_chord_mesh
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} (hClosed : γ 0 = γ 1)
    {U : Set E} (ρ : E → AddCircle (1 : ℝ)) (hρ : ContinuousOn ρ U)
    (hSmall : ∃ d : ℝ, 0 < d ∧ ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      a < b → b-a < d →
      let l := lineMap (γ a) (γ b)
      ∃ q : E → ℝ, MapsTo l (Icc (0 : ℝ) 1) U ∧
        EqOn (fun t ↦ (q (l t) : AddCircle (1 : ℝ))) (ρ ∘ l) (Icc 0 1) ∧
        StrictMonoOn (q ∘ l) (Icc (0 : ℝ) 1) ∧
        q (γ a) = a ∧ q (γ b) = b ∧
        (q ∘ l) '' Icc (0 : ℝ) 1 = Icc a b) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀,
      let node := fun k : ℕ ↦ (k : ℝ) / (N : ℝ)
      let edge := fun i : Fin N ↦ segment ℝ (γ (node i.val)) (γ (node (i.val + 1)))
      let P := ⋃ i, edge i
      P ⊆ U ∧
      (∀ i j : Fin N, i ≠ j → edge i ∩ edge j =
        {γ (node i.val),γ (node (i.val+1))} ∩ {γ (node j.val),γ (node (j.val+1))}) ∧
      ∃ e : P ≃ₜ AddCircle (1 : ℝ), ∀ z : P, e z = ρ z.val := by
  obtain ⟨cutoff,hCutoff,hMesh⟩ := exists_uniform_mesh_simple_inscribed_polygon_of_chord_mesh_with_phases hClosed ρ hρ hSmall
  refine ⟨cutoff,hCutoff,fun N hN ↦ ?_⟩
  obtain ⟨hCarrier,hIncidence,hReadout,_⟩ := hMesh N hN
  exact ⟨hCarrier,hIncidence,hReadout⟩

/-- A closed curve with smooth real lifts of one continuous longitudinal
circle coordinate admits simple inscribed polygons at every sufficiently
fine uniform mesh. The actual polygonal carrier is homeomorphic to the
circle by restriction of that same collar coordinate. -/
public theorem exists_uniform_mesh_simple_inscribed_polygon
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} (hγ : ContDiff ℝ 1 γ) (hClosed : γ 0 = γ 1)
    {U : Set E} (ρ : E → AddCircle (1 : ℝ)) (hρ : ContinuousOn ρ U)
    (hCharts : ∀ x ∈ Icc (0 : ℝ) 1, ∃ (W : Set E) (q : E → ℝ), IsOpen W ∧
      γ x ∈ W ∧ W ⊆ U ∧ ContDiffOn ℝ 1 q W ∧
      EqOn (fun y ↦ (q y : AddCircle (1 : ℝ))) ρ W ∧ q ∘ γ =ᶠ[𝓝 x] id) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀,
      let node := fun k : ℕ ↦ (k : ℝ) / (N : ℝ)
      let edge := fun i : Fin N ↦ segment ℝ (γ (node i.val)) (γ (node (i.val + 1)))
      let P := ⋃ i, edge i
      P ⊆ U ∧
      (∀ i j : Fin N, i ≠ j → edge i ∩ edge j =
        {γ (node i.val),γ (node (i.val+1))} ∩ {γ (node j.val),γ (node (j.val+1))}) ∧
      ∃ e : P ≃ₜ AddCircle (1 : ℝ), ∀ z : P, e z = ρ z.val :=
  exists_uniform_mesh_simple_inscribed_polygon_of_chord_mesh hClosed ρ hρ
    (exists_uniform_longitudinal_chord_mesh hγ ρ hCharts)

/-- A smooth circle-valued collar projection that reads the original
periodic coordinate has the real longitudinal lifts used in the chord
construction. A branch near each point is obtained by rotating that
point to one and taking its local angle. -/
public theorem exists_longitudinal_lifts_of_circle_collar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} (hγ : Continuous γ) {U : Set E} (hU : IsOpen U)
    (hγU : MapsTo γ (Icc (0 : ℝ) 1) U)
    (σ : E → Circle) (hσ : ContDiffOn ℝ 1 (fun z ↦ (σ z : ℂ)) U)
    (hRead : ∀ t : ℝ, σ (γ t) = Circle.exp ((2 * Real.pi) * t)) :
    let e := AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
    let ρ := e.symm ∘ σ
    ContinuousOn ρ U ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∃ (W : Set E) (q : E → ℝ), IsOpen W ∧
        γ x ∈ W ∧ W ⊆ U ∧ ContDiffOn ℝ 1 q W ∧
        EqOn (fun y ↦ (q y : AddCircle (1 : ℝ))) ρ W ∧ q ∘ γ =ᶠ[𝓝 x] id := by
  intro e ρ
  have hσC : ContinuousOn σ U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact Continuous.subtype_mk hσ.continuousOn.domRestrict _
  refine ⟨e.symm.continuous.comp_continuousOn hσC,fun x hx ↦ ?_⟩
  let k := 2 * Real.pi
  have hk : 0 < k := mul_pos (by norm_num) Real.pi_pos
  let a : Circle := Circle.exp (-(k*x))
  let Z (y : E) : ℂ := (a * σ y : Circle)
  have hZ : ContDiffOn ℝ 1 Z U := by
    simpa only [Z,Circle.coe_mul] using (contDiffOn_const.mul hσ)
  have hZX : Z (γ x) = 1 := by
    have h : a * σ (γ x) = 1 := by
      rw [hRead x,show a = Circle.exp (-(k*x)) from rfl,← Circle.exp_add]
      change Circle.exp (-(k*x) + k*x) = 1
      rw [neg_add_cancel,Circle.exp_zero]
    exact congrArg Subtype.val h
  let B : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo (-1) 1
  let W := U ∩ (fun y ↦ ((Z y).re,(Z y).im)) ⁻¹' B
  have hW : IsOpen W := ((Complex.continuous_re.comp_continuousOn hZ.continuousOn).prodMk
    (Complex.continuous_im.comp_continuousOn hZ.continuousOn)).isOpen_inter_preimage hU
    (isOpen_Ioi.prod isOpen_Ioo)
  have hWγ : γ x ∈ W := by
    refine ⟨hγU hx,?_⟩
    change ((Z (γ x)).re,(Z (γ x)).im) ∈ B
    rw [hZX]
    norm_num [B]
  let q (y : E) : ℝ := x + Real.arcsin (Z y).im / k
  have hArg (y : E) (hy : y ∈ W) : Real.arcsin (Z y).im = Complex.arg (Z y) := by
    have hre : 0 < (Z y).re := hy.2.1
    rw [Complex.arg_of_re_nonneg hre.le,show ‖Z y‖ = 1 from Circle.norm_coe _,div_one]
  have hQ : ContDiffOn ℝ 1 q W := by
    intro y hy
    have him : (Z y).im ∈ Ioo (-1 : ℝ) 1 := hy.2.2
    have hIm : ContDiffAt ℝ 1 (fun z ↦ (Z z).im) y :=
      Complex.imCLM.contDiff.contDiffAt.comp y ((hZ y hy.1).contDiffAt (hU.mem_nhds hy.1))
    have hArc := (Real.contDiffAt_arcsin him.1.ne' him.2.ne).comp y hIm
    exact (contDiffAt_const.add (hArc.div_const k)).contDiffWithinAt
  have hLift : EqOn (fun y ↦ (q y : AddCircle (1 : ℝ))) ρ W := by
    intro y hy
    apply e.injective
    change e (q y : AddCircle (1 : ℝ)) = e (e.symm (σ y))
    rw [e.apply_symm_apply,show e = AddCircle.homeomorphCircle one_ne_zero from rfl,
      AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,div_one]
    change Circle.exp (k * (x + Real.arcsin (Z y).im / k)) = σ y
    rw [hArg y hy,mul_add,mul_div_cancel₀ _ hk.ne',Circle.exp_add,
      show Circle.exp (Complex.arg (Z y)) = a * σ y from Circle.exp_arg _,
      ← mul_assoc,show a = Circle.exp (-(k*x)) from rfl,← Circle.exp_add,
      add_neg_cancel,Circle.exp_zero,one_mul]
  refine ⟨W,q,hW,hWγ,inter_subset_left,hQ,hLift,?_⟩
  have hWC := hγ.continuousAt.preimage_mem_nhds (hW.mem_nhds hWγ)
  have hAK : Continuous (fun t : ℝ ↦ k * (t-x)) := continuous_const.mul
    (continuous_id.sub continuous_const)
  have hAx : k * (x-x) ∈ Ioo (-Real.pi) Real.pi := by simpa using Real.pi_pos
  have hAC := hAK.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hAx)
  filter_upwards [hWC,hAC] with t ht htA
  have hE : a * σ (γ t) = Circle.exp (k * (t-x)) := by
    rw [hRead t,show a = Circle.exp (-(k*x)) from rfl,← Circle.exp_add]
    congr 1
    change -(k*x) + k*t = k * (t-x)
    ring
  change x + Real.arcsin (Z (γ t)).im / k = t
  rw [hArg _ ht,show Z (γ t) = ((Circle.exp (k * (t-x)) : Circle) : ℂ) from congrArg Subtype.val hE,
    Circle.arg_exp htA.1 htA.2.le]
  field_simp
  ring

end LeanGeometry.Ilmanen1995
