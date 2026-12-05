module

public import LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Basic.Sign.Basic
import LeanGeometry.Ilmanen1995.TransverseCornerCharts

/-! # Finite sign strata of transverse material cuts -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set SignType
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ

/-- A subset covered in neighborhoods of every point of an enclosing
compact set by finitely many preconnected subsets has finitely many
connected components. The subset itself can omit parts of its frontier. -/
public theorem finite_connectedComponents_of_compact_local_finite_cover
    {M : Type*} [TopologicalSpace M] {K A : Set M} (hK : IsCompact K) (hAK : A ⊆ K)
    {ι : Type*} [Finite ι]
    (hLocal : ∀ x ∈ K, ∃ (U : Set M) (D : ι → Set M), IsOpen U ∧ x ∈ U ∧
      (∀ j, IsPreconnected (D j) ∧ D j ⊆ A) ∧ A ∩ U ⊆ ⋃ j, D j) :
    Finite (ConnectedComponents A) := by
  classical
  choose U D hU hx hD hAD using fun x : K ↦ hLocal x x.property
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover U hU (fun x hxK ↦ mem_iUnion.mpr ⟨⟨x, hxK⟩, hx _⟩)
  let P := {p : T × ι // (D p.1.val p.2).Nonempty}
  let x (p : P) := p.property.choose
  have hxD (p : P) : x p ∈ D p.val.1.val p.val.2 := p.property.choose_spec
  let repr (p : P) : A := ⟨x p, (hD _ _).2 (hxD p)⟩
  apply Finite.of_surjective (fun p : P ↦ ConnectedComponents.mk (repr p))
  intro C
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe C
  obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.mp (hT (hAK q.property))
  obtain ⟨j, hqj⟩ := mem_iUnion.mp (hAD i ⟨q.property, hqi⟩)
  let p : P := ⟨(⟨i, hi⟩, j), ⟨q.val, hqj⟩⟩
  have hpre : IsPreconnected ((Subtype.val : A → M) ⁻¹' D i j) := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr (hD i j).2]
    exact (hD i j).1
  refine ⟨p, ConnectedComponents.coe_eq_coe'.mpr ?_⟩
  exact hpre.subset_connectedComponent hqj (hxD p)

private theorem exists_linear_transverse_to_covector {A : Plane →L[ℝ] ℝ} (hA : A ≠ 0) :
    ∃ B : Plane →L[ℝ] ℝ, LinearIndependent ℝ ![A, B] := by
  by_cases h : A (1, 0) = 0
  · exact ⟨ContinuousLinearMap.fst ℝ ℝ ℝ,
      linearIndependent_pair_of_covector_transverse hA h (by norm_num)⟩
  · let v : Plane := (-(A (0, 1)), A (1, 0))
    have hv : v = (-(A (0, 1))) • ((1, 0) : Plane) + A (1, 0) • ((0, 1) : Plane) := by
      ext <;> simp [v]
    have hav : A v = 0 := by
      rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    exact ⟨ContinuousLinearMap.snd ℝ ℝ ℝ,
      linearIndependent_pair_of_covector_transverse hA hav h⟩

private theorem exists_planar_coordinate_functions
    {ι : Type*} (f : ι → Plane → ℝ) {U : Set Plane} {x : Plane}
    (hf : ∀ i, ContDiffOn ℝ 1 (f i) U)
    (hReg : ∀ i, f i x = 0 → fderiv ℝ (f i) x ≠ 0)
    (hPair : ∀ i j, i ≠ j → f i x = 0 → f j x = 0 →
      LinearIndependent ℝ ![fderiv ℝ (f i) x, fderiv ℝ (f j) x])
    (hNoTriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      f i x = 0 → f j x = 0 → f k x ≠ 0) :
    ∃ F G : Plane → ℝ, ContDiffOn ℝ 1 F U ∧ ContDiffOn ℝ 1 G U ∧
      LinearIndependent ℝ ![fderiv ℝ F x, fderiv ℝ G x] ∧
      ∀ i, f i x = 0 → f i = F ∨ f i = G := by
  classical
  by_cases h₁ : ∃ i, f i x = 0
  · obtain ⟨i, hi⟩ := h₁
    by_cases h₂ : ∃ j, j ≠ i ∧ f j x = 0
    · obtain ⟨j, hji, hj⟩ := h₂
      refine ⟨f i, f j, hf i, hf j, hPair i j hji.symm hi hj, fun k hk ↦ ?_⟩
      by_cases hki : k = i
      · exact Or.inl (congrArg f hki)
      by_cases hkj : k = j
      · exact Or.inr (congrArg f hkj)
      exact (hNoTriple i j k hji.symm (Ne.symm hki) (Ne.symm hkj) hi hj hk).elim
    · obtain ⟨B, hB⟩ := exists_linear_transverse_to_covector (hReg i hi)
      refine ⟨f i, B, hf i, B.contDiff.contDiffOn, ?_, fun j hj ↦ Or.inl ?_⟩
      · rwa [B.hasFDerivAt.fderiv]
      · exact congrArg f (by by_contra hji; exact h₂ ⟨j, hji, hj⟩)
  · let F := ContinuousLinearMap.fst ℝ ℝ ℝ
    let G := ContinuousLinearMap.snd ℝ ℝ ℝ
    refine ⟨F, G, F.contDiff.contDiffOn, G.contDiff.contDiffOn, ?_, fun i hi ↦ (h₁ ⟨i, hi⟩).elim⟩
    rw [F.hasFDerivAt.fderiv, G.hasFDerivAt.fderiv]
    have hF : F ≠ 0 := by
      intro h
      have hv := DFunLike.congr_fun h ((1, 0) : Plane)
      norm_num [F] at hv
    exact linearIndependent_pair_of_covector_transverse hF (v := (0, 1)) rfl (by norm_num [G])

/-- For finitely many regular cuts with at most two meeting transversely at
a point, an actual rectangular chart resolves every cut sign into a
constant, its first coordinate, or its second coordinate. -/
public theorem exists_rectangular_chart_determines_arrangement_signs
    {ι : Type*} [Finite ι] (f : ι → Plane → ℝ) {U : Set Plane} (hU : IsOpen U)
    {x : Plane} (hx : x ∈ U) (hf : ∀ i, ContDiffOn ℝ 1 (f i) U)
    (hReg : ∀ i, f i x = 0 → fderiv ℝ (f i) x ≠ 0)
    (hPair : ∀ i j, i ≠ j → f i x = 0 → f j x = 0 →
      LinearIndependent ℝ ![fderiv ℝ (f i) x, fderiv ℝ (f j) x])
    (hNoTriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      f i x = 0 → f j x = 0 → f k x ≠ 0) :
    ∃ (d : OpenPartialHomeomorph Plane Plane) (r : ℝ), 0 < r ∧ x ∈ d.source ∧
      d.source ⊆ U ∧ d.target = Ioo (-r) r ×ˢ Ioo (-r) r ∧
      ∀ i, EqOn (fun z ↦ sign (f i z)) (fun _ ↦ sign (f i x)) d.source ∨
        EqOn (f i) (Prod.fst ∘ d) d.source ∨ EqOn (f i) (Prod.snd ∘ d) d.source := by
  have hNear (i : ι) : ∀ᶠ z in 𝓝 x, f i x ≠ 0 → sign (f i z) = sign (f i x) := by
    by_cases hi : f i x = 0
    · exact Eventually.of_forall fun _ h ↦ (h hi).elim
    have hc : ContinuousAt (f i) x := (hf i).continuousOn.continuousAt (hU.mem_nhds hx)
    rcases lt_or_gt_of_ne hi with hn | hp
    · filter_upwards [hc.eventually_lt continuousAt_const hn] with z hz _
      rw [sign_neg hz, sign_neg hn]
    · filter_upwards [continuousAt_const.eventually_lt hc hp] with z hz _
      rw [sign_pos hz, sign_pos hp]
  have hh : U ∩ {z | ∀ i, f i x ≠ 0 → sign (f i z) = sign (f i x)} ∈ 𝓝 x :=
    inter_mem (hU.mem_nhds hx) (eventually_all.mpr hNear)
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.mp hh
  obtain ⟨F, G, hF, hG, hFG, hActive⟩ := exists_planar_coordinate_functions f hf hReg hPair hNoTriple
  have hVU : V ⊆ U := hV.trans inter_subset_left
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Module.finrank_prod]
  obtain ⟨d, r, hr, hxd, hdV, htarget, _, hcoord, _, _⟩ :=
    exists_rectangular_chart_of_independent_scalar_differentials hdim (by norm_num : (1 : ℕ∞ω) ≠ 0)
      hVo hxV (hF.mono hVU) (hG.mono hVU) hFG
  refine ⟨d, r, hr, hxd, hdV.trans hVU, htarget, fun i ↦ ?_⟩
  by_cases hi : f i x = 0
  · rcases hActive i hi with h | h
    · refine Or.inr (Or.inl fun z hz ↦ ?_)
      have hd := congrArg Prod.fst (hcoord hz)
      change (d z).1 = F z - F x at hd
      rw [← h, hi, sub_zero] at hd
      exact hd.symm
    · refine Or.inr (Or.inr fun z hz ↦ ?_)
      have hd := congrArg Prod.snd (hcoord hz)
      change (d z).2 = G z - G x at hd
      rw [← h, hi, sub_zero] at hd
      exact hd.symm
  · exact Or.inl fun z hz ↦ (hV (hdV hz)).2 i hi


private theorem convex_sign_fiber (s : SignType) : Convex ℝ {u : ℝ | sign u = s} := by
  cases s
  · rw [show {u : ℝ | sign u = SignType.zero} = {0} from Set.ext fun _ ↦ sign_eq_zero_iff]
    exact convex_singleton (0 : ℝ)
  · rw [show {u : ℝ | sign u = SignType.neg} = Iio 0 from Set.ext fun _ ↦ sign_eq_neg_one_iff]
    exact convex_Iio (0 : ℝ)
  · rw [show {u : ℝ | sign u = SignType.pos} = Ioi 0 from Set.ext fun _ ↦ sign_eq_one_iff]
    exact convex_Ioi (0 : ℝ)

/-- Every union of sign strata contained in a compact set has finitely many
components for finitely many cuts with regular points, transverse crossings
and no triple points. Sign strata may include zero signs and need not be closed. -/
public theorem finite_connectedComponents_of_material_sign_region
    {ι M : Type*} [Finite ι] [TopologicalSpace M]
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : ∀ x, ∃ j, x ∈ (a j).source)
    (p : ℕ → Plane → M) (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (f : ι → M → ℝ) (hf : ∀ i j, ContDiffOn ℝ 1 (f i ∘ p j) (a j).target)
    (K : Set M) (hK : IsCompact K) (C : Set (ι → SignType))
    (hSub : {x | (fun i ↦ sign (f i x)) ∈ C} ⊆ K)
    (hReg : ∀ j x, x ∈ K → x ∈ (a j).source → ∀ i, f i x = 0 →
      fderiv ℝ (f i ∘ p j) (a j x) ≠ 0)
    (hPair : ∀ j x, x ∈ K → x ∈ (a j).source → ∀ i k,
      i ≠ k → f i x = 0 → f k x = 0 →
      LinearIndependent ℝ ![fderiv ℝ (f i ∘ p j) (a j x), fderiv ℝ (f k ∘ p j) (a j x)])
    (hNoTriple : ∀ x ∈ K, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      f i x = 0 → f j x = 0 → f k x ≠ 0) :
    Finite (ConnectedComponents ↥{x | (fun i ↦ sign (f i x)) ∈ C}) := by
  classical
  let A := {x | (fun i ↦ sign (f i x)) ∈ C}
  apply finite_connectedComponents_of_compact_local_finite_cover (ι := SignType × SignType) hK hSub
  intro x hx
  obtain ⟨j, hxj⟩ := hCover x
  let e := a j
  let F (i : ι) := f i ∘ p j
  have hEq (q : M) (hq : q ∈ e.source) (i : ι) : F i (e q) = f i q := by
    change f i (p j (e q)) = f i q
    rw [hInv j (e.map_source hq), e.left_inv hq]
  have hEx : e x ∈ e.target := e.map_source hxj
  obtain ⟨d, r, _, hd, hdsub, ht, hSign⟩ :=
    exists_rectangular_chart_determines_arrangement_signs F e.open_target hEx (fun i ↦ hf i j)
      (by simpa only [hEq x hxj] using hReg j x hx hxj)
      (by simpa only [hEq x hxj] using hPair j x hx hxj)
      (by simpa only [hEq x hxj] using hNoTriple x hx)
  let U := e.source ∩ e ⁻¹' d.source
  let J (s : SignType) : Set ℝ := Ioo (-r) r ∩ {u | sign u = s}
  let H (s : SignType × SignType) := J s.1 ×ˢ J s.2
  let inv := e.symm ∘ d.symm
  let B (s : SignType × SignType) := inv '' H s
  let D (s : SignType × SignType) := if (A ∩ B s).Nonempty then B s else ∅
  have hH (s : SignType × SignType) : H s ⊆ d.target := by
    rw [ht]
    exact fun w hw ↦ ⟨hw.1.1, hw.2.1⟩
  have hInvSource {s : SignType × SignType} {w : Plane} (hw : w ∈ H s) : inv w ∈ U := by
    have hdw := d.map_target (hH s hw)
    exact ⟨e.map_target (hdsub hdw), by
      change e (e.symm (d.symm w)) ∈ d.source
      rwa [e.right_inv (hdsub hdw)]⟩
  have hInvCoord {s : SignType × SignType} {w : Plane} (hw : w ∈ H s) : d (e (inv w)) = w := by
    change d (e (e.symm (d.symm w))) = w
    rw [e.right_inv (hdsub (d.map_target (hH s hw))), d.right_inv (hH s hw)]
  have hBPre (s : SignType × SignType) : IsPreconnected (B s) := by
    have hpre : IsPreconnected (H s) :=
      ((convex_Ioo (-r) r).inter (convex_sign_fiber s.1)).isPreconnected.prod
        (((convex_Ioo (-r) r).inter (convex_sign_fiber s.2)).isPreconnected)
    exact hpre.image inv (e.continuousOn_symm.comp (d.continuousOn_symm.mono (hH s))
      (fun _ hw ↦ hdsub (d.map_target (hH s hw))))
  have hConstant (s : SignType × SignType) {q q' : M} (hq : q ∈ B s) (hq' : q' ∈ B s) :
      (fun i ↦ sign (f i q)) = fun i ↦ sign (f i q') := by
    obtain ⟨w, hw, rfl⟩ := hq
    obtain ⟨w', hw', rfl⟩ := hq'
    have hz := hInvSource hw
    have hz' := hInvSource hw'
    funext i
    rw [← hEq (inv w) hz.1 i, ← hEq (inv w') hz'.1 i]
    rcases hSign i with h | h | h
    · exact (h hz.2).trans (h hz'.2).symm
    · rw [h hz.2, h hz'.2, comp_apply, comp_apply, hInvCoord hw, hInvCoord hw']
      exact hw.1.2.trans hw'.1.2.symm
    · rw [h hz.2, h hz'.2, comp_apply, comp_apply, hInvCoord hw, hInvCoord hw']
      exact hw.2.2.trans hw'.2.2.symm
  refine ⟨U, D, e.isOpen_inter_preimage d.open_source, ⟨hxj, hd⟩, ?_, ?_⟩
  · intro s
    by_cases hs : (A ∩ B s).Nonempty
    · rw [show D s = B s from ite_eq_left hs]
      obtain ⟨q, hq⟩ := hs
      exact ⟨hBPre s, fun z hz ↦ show _ ∈ C from hConstant s hz hq.2 ▸ hq.1⟩
    · rw [show D s = ∅ from ite_eq_right hs]
      exact ⟨isPreconnected_empty, empty_subset _⟩
  · intro q hq
    let w := d (e q)
    have hw : w ∈ d.target := d.map_source hq.2.2
    have hbox : w ∈ Ioo (-r) r ×ˢ Ioo (-r) r := ht ▸ hw
    let s : SignType × SignType := (sign w.1, sign w.2)
    have hqB : q ∈ B s := by
      refine ⟨w, ⟨⟨hbox.1, rfl⟩, ⟨hbox.2, rfl⟩⟩, ?_⟩
      change e.symm (d.symm (d (e q))) = q
      rw [d.left_inv hq.2.2, e.left_inv hq.2.1]
    exact mem_iUnion.mpr ⟨s, by rw [show D s = B s from ite_eq_left ⟨q, hq.1, hqB⟩]; exact hqB⟩


namespace ProperImmersedSurfaceSlice

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A compact ambient-ball cut of the material surface, with finitely many
transverse regular levels deleted, has finitely many connected components.
The endpoint allows either the open ball or the closed ball. -/
public theorem finite_connectedComponents_ball_off_transverse_levels
    (S : ProperImmersedSurfaceSlice M E) {ι : Type*} [Finite ι]
    (f : ι → M → ℝ) (u : ι → ℝ) (y : E) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ i j, ContDiffOn ℝ 1 (f i ∘ S.inverse j) (S.charts j).target)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ∀ i, f i x = u i →
      fderiv ℝ (f i ∘ S.inverse j) (S.charts j x) ≠ 0)
    (hPair : ∀ j x, x ∈ (S.charts j).source → ∀ i k, i ≠ k → f i x = u i → f k x = u k →
      LinearIndependent ℝ ![fderiv ℝ (f i ∘ S.inverse j) (S.charts j x),
        fderiv ℝ (f k ∘ S.inverse j) (S.charts j x)])
    (hNoTriple : ∀ x i j k, i ≠ j → i ≠ k → j ≠ k → f i x = u i → f j x = u j →
      f k x ≠ u k)
    (hSphereReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x - y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0)
    (hSpherePair : ∀ j x, x ∈ (S.charts j).source → ∀ i, f i x = u i →
      ‖S.position x - y‖ ^ 2 = r ^ 2 →
      LinearIndependent ℝ ![fderiv ℝ (f i ∘ S.inverse j) (S.charts j x),
        fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x)])
    (hSphereAvoidsPairs : ∀ x i k, i ≠ k → f i x = u i → f k x = u k →
      ‖S.position x - y‖ ^ 2 ≠ r ^ 2) :
    Finite (ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r ∩ {x | ∀ i, f i x ≠ u i})) ∧
      Finite (ConnectedComponents ↥(S.position ⁻¹' Metric.closedBall y r ∩ {x | ∀ i, f i x ≠ u i})) := by
  let K := S.position ⁻¹' Metric.closedBall y r
  let H : Option ι → M → ℝ := fun i x ↦ match i with
    | none => ‖S.position x - y‖ ^ 2 - r ^ 2
    | some i => f i x - u i
  have hDiff : ∀ i j, ContDiffOn ℝ 1 (H i ∘ S.inverse j) (S.charts j).target := by
    intro i j
    cases i
    · exact (((S.smooth j).of_le (by norm_num)).sub contDiffOn_const).norm_sq ℝ |>.sub contDiffOn_const
    · exact (hf _ _).sub contDiffOn_const
  have hK : IsCompact K := S.proper.isCompact_preimage (isCompact_closedBall y r)
  have hReg' : ∀ j x, x ∈ K → x ∈ (S.charts j).source → ∀ i, H i x = 0 →
      fderiv ℝ (H i ∘ S.inverse j) (S.charts j x) ≠ 0 := by
    intro j x _ hx i hi
    cases i with
    | none =>
      simpa only [H, comp_def, fderiv_sub_const] using hSphereReg j x hx (sub_eq_zero.mp hi)
    | some i =>
      simpa only [H, comp_def, fderiv_sub_const] using hReg j x hx i (sub_eq_zero.mp hi)
  have hPair' : ∀ j x, x ∈ K → x ∈ (S.charts j).source → ∀ i k,
      i ≠ k → H i x = 0 → H k x = 0 →
      LinearIndependent ℝ ![fderiv ℝ (H i ∘ S.inverse j) (S.charts j x),
        fderiv ℝ (H k ∘ S.inverse j) (S.charts j x)] := by
    intro j x _ hx i k hik hi hk
    cases i with
    | none =>
      cases k with
      | none => exact (hik rfl).elim
      | some k =>
        simpa only [H, comp_def, fderiv_sub_const] using LinearIndependent.pair_symm_iff.mp
          (hSpherePair j x hx k (sub_eq_zero.mp hk) (sub_eq_zero.mp hi))
    | some i =>
      cases k with
      | none =>
        simpa only [H, comp_def, fderiv_sub_const] using
          hSpherePair j x hx i (sub_eq_zero.mp hi) (sub_eq_zero.mp hk)
      | some k =>
        simpa only [H, comp_def, fderiv_sub_const] using
          hPair j x hx i k (fun e ↦ hik (congrArg Option.some e)) (sub_eq_zero.mp hi) (sub_eq_zero.mp hk)
  have hTriple' : ∀ x ∈ K, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      H i x = 0 → H j x = 0 → H k x ≠ 0 := by
    intro x _ i j k hij hik hjk hi hj hk
    cases i <;> cases j <;> cases k <;> simp_all only [H, sub_eq_zero, ne_eq, Option.some.injEq]
    case none.some.some => exact hSphereAvoidsPairs x _ _ hjk hj hk hi
    case some.none.some => exact hSphereAvoidsPairs x _ _ hik hi hk hj
    case some.some.none => exact hSphereAvoidsPairs x _ _ hij hi hj hk
    case some.some.some => exact hNoTriple x _ _ _ hij hik hjk hi hj hk
  have hSignNone (x : M) :
      (sign (H none x) < 0 ↔ S.position x ∈ Metric.ball y r) ∧
      (sign (H none x) ≤ 0 ↔ S.position x ∈ Metric.closedBall y r) := by
    dsimp only [H]
    have hs (t : ℝ) : sign t < 0 ↔ t < 0 := by
      rw [← not_le, sign_nonneg_iff, not_le]
    rw [hs, sign_nonpos_iff, sub_neg, sub_nonpos, Metric.mem_ball, Metric.mem_closedBall,
      dist_eq_norm, sq_lt_sq₀ (norm_nonneg _) hr, sq_le_sq₀ (norm_nonneg _) hr]
    simp only [and_self]
  have hSignSome (x : M) :
      (∀ i, sign (H (some i) x) ≠ 0) ↔ ∀ i, f i x ≠ u i := by
    simp only [H, ne_eq, sign_eq_zero_iff, sub_eq_zero]
  let C₁ : Set (Option ι → SignType) := {s | s none < 0 ∧ ∀ i, s (some i) ≠ 0}
  let C₂ : Set (Option ι → SignType) := {s | s none ≤ 0 ∧ ∀ i, s (some i) ≠ 0}
  have hEq₁ : {x | (fun i ↦ sign (H i x)) ∈ C₁} =
      S.position ⁻¹' Metric.ball y r ∩ {x | ∀ i, f i x ≠ u i} := by
    ext x
    exact and_congr (hSignNone x).1 (hSignSome x)
  have hEq₂ : {x | (fun i ↦ sign (H i x)) ∈ C₂} =
      S.position ⁻¹' Metric.closedBall y r ∩ {x | ∀ i, f i x ≠ u i} := by
    ext x
    exact and_congr (hSignNone x).2 (hSignSome x)
  have hSub₁ : {x | (fun i ↦ sign (H i x)) ∈ C₁} ⊆ K := by
    rw [hEq₁]
    exact inter_subset_left.trans (preimage_mono Metric.ball_subset_closedBall)
  have hSub₂ : {x | (fun i ↦ sign (H i x)) ∈ C₂} ⊆ K := by
    rw [hEq₂]
    exact inter_subset_left
  exact ⟨hEq₁ ▸ finite_connectedComponents_of_material_sign_region S.charts S.cover S.inverse
      S.inverse_eq H hDiff K hK C₁ hSub₁ hReg' hPair' hTriple',
    hEq₂ ▸ finite_connectedComponents_of_material_sign_region S.charts S.cover S.inverse
      S.inverse_eq H hDiff K hK C₂ hSub₂ hReg' hPair' hTriple'⟩

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
