module

public import LeanGeometry.Ilmanen1995.SharedEdgeReparametrization
public import LeanGeometry.Ilmanen1995.UnorientedTriangleSeams

/-! # Shared physical arc cancellation with either endpoint order -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

private theorem reverseUnit_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1-t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

private theorem reverseUnit_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    1-t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩

private theorem exists_continuous_sharedEdge_reparam
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {p q : ℝ → M} (hp : ContinuousOn p (Icc (0 : ℝ) 1)) (hq : ContinuousOn q (Icc (0 : ℝ) 1))
    (hpInj : InjOn p (Icc (0 : ℝ) 1)) (hqInj : InjOn q (Icc (0 : ℝ) 1))
    (hSame : p '' Icc (0 : ℝ) 1 = q '' Icc (0 : ℝ) 1) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ EqOn p (q ∘ φ) (Icc (0 : ℝ) 1) ∧
      BijOn φ (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  let I := Icc (0 : ℝ) 1
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let P := hp.domRestrict.isClosedEmbedding hpInj.injective
  let Q := hq.domRestrict.isClosedEmbedding hqInj.injective
  have hRange : range (fun t : I ↦ p t.val) = range (fun t : I ↦ q t.val) := by
    have h (f : ℝ → M) : range (fun t : I ↦ f t.val) = f '' I := by
      ext y
      exact ⟨fun ⟨t,ht⟩ ↦ ⟨t,t.property,ht⟩,fun ⟨t,ht,h⟩ ↦ ⟨⟨t,ht⟩,h⟩⟩
    rw [h,h,hSame]
  let eP := P.isEmbedding.toHomeomorph
  let eQ := Q.isEmbedding.toHomeomorph
  let e := (eP.trans (Homeomorph.setCongr hRange)).trans eQ.symm
  have hMap (t : I) : p t.val = q (e t).val := by
    have h := eQ.apply_symm_apply (Homeomorph.setCongr hRange (eP t))
    exact (congrArg Subtype.val h).symm
  let φ (t : ℝ) : ℝ := (e (projIcc 0 1 zero_le_one t)).val
  have hCont : Continuous φ := continuous_subtype_val.comp (e.continuous.comp continuous_projIcc)
  have hφ (t : ℝ) (ht : t ∈ I) : φ t = (e ⟨t,ht⟩).val := by
    simp [φ,projIcc_of_mem zero_le_one ht]
  have hOther (t : ℝ) (ht : t ∈ I) : φ t ∈ I := hφ t ht ▸ (e ⟨t,ht⟩).property
  have hComp (t : ℝ) (ht : t ∈ I) : p t = q (φ t) :=
    (hMap ⟨t,ht⟩).trans (congrArg q (hφ t ht).symm)
  have hInj : InjOn φ I := by
    intro x hx y hy h
    exact hpInj hx hy ((hComp x hx).trans ((congrArg q h).trans (hComp y hy).symm))
  have hSurj (s : ℝ) (hs : s ∈ I) : ∃ t ∈ I, φ t = s := by
    let t := e.symm ⟨s,hs⟩
    refine ⟨t.val,t.property,?_⟩
    rw [hφ t.val t.property]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨s,hs⟩)
  exact ⟨φ,hCont,fun _ ht ↦ hComp _ ht,fun _ ht ↦ hOther _ ht,hInj,fun _ ht ↦ hSurj _ ht⟩

/-- Two embedded traversals of the same compact material arc preserve
or reverse the two endpoints. -/
public theorem sharedEdge_unit_endpoints_either_order
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {p q : ℝ → M} (hp : ContinuousOn p (Icc (0 : ℝ) 1)) (hq : ContinuousOn q (Icc (0 : ℝ) 1))
    (hpInj : InjOn p (Icc (0 : ℝ) 1)) (hqInj : InjOn q (Icc (0 : ℝ) 1))
    (hSame : p '' Icc (0 : ℝ) 1 = q '' Icc (0 : ℝ) 1) :
    (p 0 = q 0 ∧ p 1 = q 1) ∨ (p 0 = q 1 ∧ p 1 = q 0) := by
  obtain ⟨φ,hCont,hComp,hB⟩ := exists_continuous_sharedEdge_reparam hp hq hpInj hqInj hSame
  have hOther (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : φ s ∈ Icc (0 : ℝ) 1 := hB.mapsTo hs
  have hComp (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : p s = q (φ s) := hComp hs
  have hInj := hB.injOn
  have hSurj (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ∃ t ∈ Icc (0 : ℝ) 1, φ t = s := hB.surjOn hs
  let I := Icc (0 : ℝ) 1
  have h0 : (0 : ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ I := right_mem_Icc.mpr zero_le_one
  obtain ⟨s,hs,hφs⟩ := hSurj 0 h0
  obtain ⟨t,ht,hφt⟩ := hSurj 1 h1
  by_cases h : φ 0 ≤ φ 1
  · have hm := hCont.continuousOn.strictMonoOn_of_injOn_Icc zero_le_one h hInj
    have he0 := le_antisymm ((hm.monotoneOn h0 hs hs.1).trans_eq hφs) (hOther 0 h0).1
    have he1 := le_antisymm (hOther 1 h1).2 (hφt.symm.trans_le (hm.monotoneOn ht h1 ht.2))
    exact Or.inl ⟨(hComp _ h0).trans (congrArg q he0), (hComp _ h1).trans (congrArg q he1)⟩
  · have hm := hCont.continuousOn.strictAntiOn_of_injOn_Icc zero_le_one (le_of_not_ge h) hInj
    have he0 := le_antisymm (hOther 0 h0).2 (hφt.symm.trans_le (hm.antitoneOn h0 ht ht.1))
    have he1 := le_antisymm ((hm.antitoneOn hs h1 hs.2).trans_eq hφs) (hOther 1 h1).1
    exact Or.inr ⟨(hComp _ h0).trans (congrArg q he0), (hComp _ h1).trans (congrArg q he1)⟩

/-- Two matched points of embedded regular material edge paths have
ambient velocities differing by a nonzero signed speed factor. A scalar
observation with nonzero target speed differentiates the actual local
change of parameter. The endpoint order is irrelevant here. -/
public theorem exists_deriv_smul_of_same_sharedEdge
    {M E : Type*} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q : ℝ → M} (hp : ContinuousOn p (Icc (0 : ℝ) 1)) (hq : ContinuousOn q (Icc (0 : ℝ) 1))
    (hpInj : InjOn p (Icc (0 : ℝ) 1)) (hqInj : InjOn q (Icc (0 : ℝ) 1))
    (hSame : p '' Icc (0 : ℝ) 1 = q '' Icc (0 : ℝ) 1)
    (F : M → E)
    (hpF : ContDiffOn ℝ 1 (F ∘ p) (Ioo (0 : ℝ) 1))
    (hqF : ContDiffOn ℝ 1 (F ∘ q) (Ioo (0 : ℝ) 1))
    (hpVel : ∀ t ∈ Ioo (0 : ℝ) 1, deriv (F ∘ p) t ≠ 0)
    (hqVel : ∀ t ∈ Ioo (0 : ℝ) 1, deriv (F ∘ q) t ≠ 0)
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (hMatch : p s = q t) :
    ∃ r : ℝ, r ≠ 0 ∧ deriv (F ∘ p) s = r • deriv (F ∘ q) t := by
  obtain ⟨φ,hCont,hEq,hBij⟩ := exists_continuous_sharedEdge_reparam hp hq hpInj hqInj hSame
  have hφt : φ s = t := hqInj (hBij.mapsTo (Ioo_subset_Icc_self hs)) (Ioo_subset_Icc_self ht)
    ((hEq (Ioo_subset_Icc_self hs)).symm.trans hMatch)
  have hNear : F ∘ p =ᶠ[𝓝 s] (F ∘ q) ∘ φ := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
    exact congrArg F (hEq (Ioo_subset_Icc_self hx))
  have hp₀ := (hpF s hs).contDiffAt (Ioo_mem_nhds hs.1 hs.2)
  have hq₀ := (hqF t ht).contDiffAt (Ioo_mem_nhds ht.1 ht.2)
  let v := deriv (F ∘ q) t
  let L := innerSL ℝ v
  have hObs : deriv (L ∘ (F ∘ q)) (φ s) ≠ 0 := by
    rw [hφt, (L.hasFDerivAt.comp_hasDerivAt t hq₀.differentiableAt_one.hasDerivAt).deriv]
    change innerSL ℝ v v ≠ 0
    rw [innerSL_apply_apply,real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hqVel t ht))
  have hφ := contDiffAt_sharedEdge_reparam_of_scalar one_ne_zero hCont.continuousAt
    (L.contDiff.contDiffAt.comp s hp₀) (hφt.symm ▸ L.contDiff.contDiffAt.comp t hq₀) hObs
    (hNear.fun_comp L)
  have hD : deriv (F ∘ p) s = deriv φ s • deriv (F ∘ q) t := by
    have hq₁ : DifferentiableAt ℝ (F ∘ q) (φ s) := hφt.symm ▸ hq₀.differentiableAt_one
    rw [hNear.deriv_eq, (hq₁.hasDerivAt.scomp s hφ.differentiableAt_one.hasDerivAt).deriv,hφt]
  refine ⟨deriv φ s,fun hZero ↦ hpVel s hs ?_,hD⟩
  rw [hD,hZero,zero_smul]

/-- Opposite material seam conormals cancel regardless of each face's parameter orientation. -/
public theorem integral_signedGeodesicEdgeDensity_cancel_of_same_sharedEdge
    {M E : Type*} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q : ℝ → M} (hp : ContinuousOn p (Icc (0 : ℝ) 1)) (hq : ContinuousOn q (Icc (0 : ℝ) 1))
    (hpInj : InjOn p (Icc (0 : ℝ) 1)) (hqInj : InjOn q (Icc (0 : ℝ) 1))
    (hSame : p '' Icc (0 : ℝ) 1 = q '' Icc (0 : ℝ) 1)
    (F : M → E)
    (hpF : ContDiffOn ℝ 2 (F ∘ p) (Ioo (0 : ℝ) 1))
    (hqF : ContDiffOn ℝ 2 (F ∘ q) (Ioo (0 : ℝ) 1))
    (hpVel : ∀ t ∈ Ioo (0 : ℝ) 1, deriv (F ∘ p) t ≠ 0)
    (hqVel : ∀ t ∈ Ioo (0 : ℝ) 1, deriv (F ∘ q) t ≠ 0)
    (n₁ n₂ : ℝ → E)
    (hNormal : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, p s = q t → n₁ s = -n₂ t) :
    (∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (F ∘ p) n₁ t) =
      -(∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (F ∘ q) n₂ t) := by
  rcases sharedEdge_unit_endpoints_either_order hp hq hpInj hqInj hSame with hEnds | hEnds
  · let r (t : ℝ) := 1-t
    have hMaps : MapsTo r (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun _ ht ↦ reverseUnit_mem_Icc ht
    have hMaps' : MapsTo r (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1) := fun _ ht ↦ reverseUnit_mem_Ioo ht
    have hCont : Continuous r := continuous_const.sub continuous_id
    have hInj : Injective r := fun s t h ↦ sub_right_inj.mp h
    have hImage : r '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
      apply subset_antisymm hMaps.image_subset
      intro t ht
      exact ⟨r t,hMaps ht,sub_sub_cancel _ _⟩
    have hCD : ContDiff ℝ 2 r := contDiff_const.sub contDiff_id
    have hpF' : ContDiffOn ℝ 2 (F ∘ p ∘ r) (Ioo (0 : ℝ) 1) := hpF.comp hCD.contDiffOn hMaps'
    have hpVel' (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : deriv (F ∘ p ∘ r) t ≠ 0 := by
      have hD : HasDerivAt r (-1) t := by
        simpa only [zero_sub, id_eq] using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hD' := hpF.differentiableOn (by decide : (2 : ℕ∞ω) ≠ 0) _ (hMaps' ht)
      have hE := (hD'.differentiableAt (isOpen_Ioo.mem_nhds (hMaps' ht))).hasDerivAt.scomp t hD
      exact hE.deriv.trans_ne (by simpa using hpVel _ (hMaps' ht))
    have hCancel := integral_signedGeodesicEdgeDensity_cancel_of_reverse_sharedEdge
      zero_lt_one zero_lt_one (hp.comp hCont.continuousOn hMaps) hq (hpInj.comp hInj.injOn hMaps) hqInj
      ((image_image p r _).symm.trans ((congrArg (image p) hImage).trans hSame))
      ⟨by simpa only [comp_apply,r,sub_zero] using hEnds.2,
        by simpa only [comp_apply,r,sub_self] using hEnds.1⟩
      F hpF' hqF hpVel' hqVel (n₁ ∘ r) n₂
      (fun s hs t ht hst ↦ hNormal (r s) (hMaps' hs) t ht hst)
    exact (integral_signedGeodesicEdgeDensity_reverse_same_conormal (F ∘ p) n₁).symm.trans hCancel
  · exact integral_signedGeodesicEdgeDensity_cancel_of_reverse_sharedEdge
      zero_lt_one zero_lt_one hp hq hpInj hqInj hSame hEnds F hpF hqF hpVel hqVel n₁ n₂ hNormal

end LeanGeometry.Ilmanen1995
