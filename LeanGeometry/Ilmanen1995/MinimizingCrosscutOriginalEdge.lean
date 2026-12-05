module

public import LeanGeometry.Ilmanen1995.MinimizingPlanarCrosscutChain
import all LeanGeometry.Ilmanen1995.MinimizingPlanarCrosscutChain
public import LeanGeometry.Ilmanen1995.MinimizingCrosscutCorner
import all LeanGeometry.Ilmanen1995.MinimizingCrosscutTransversality
import LeanGeometry.Ilmanen1995.RegularProductCharts
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Minimized cuts at the original curved scores of a planar face -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff InnerProductSpace Topology

local notation "Plane" => ℝ × ℝ

/-- A continuous germ in the original closed complement remains in
the actual endpoint component after earlier segments are removed.
The small interval image itself supplies its preconnected subset. -/
public theorem eventually_mem_crosscutPrefix_component_of_original_complement_curve
    {D : Set ℂ} (before : List (ℂ × ℂ))
    {G : Set ℝ} (hG : IsOpen G) {γ : ℝ → ℂ} (hγ : ContinuousOn γ G)
    {s : ℝ} (hs : s ∈ G) (hFac : MapsTo γ G Dᶜ) :
    ∀ᶠ t in 𝓝 s, γ t ∈ connectedComponentIn (planarCrosscutDomain D before)ᶜ (γ s) := by
  obtain ⟨a,b,hab,hJ⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hG.mem_nhds hs)
  have hConn : IsPreconnected (γ '' Ioo a b) :=
    (convex_Ioo a b).isPreconnected.image γ (hγ.mono hJ)
  have hSub : γ '' Ioo a b ⊆ (planarCrosscutDomain D before)ᶜ := by
    rintro _ ⟨t,ht,rfl⟩ h
    exact hFac (hJ ht) ((planarCrosscutDomain_subset_avoiding D before).1 h)
  have hC := hConn.subset_connectedComponentIn (mem_image_of_mem γ hab) hSub
  exact (isOpen_Ioo.eventually_mem hab).mono fun _ ht ↦ hC (mem_image_of_mem γ ht)

/-- At both endpoints of a retained minimizing prefix, the distance to
the other endpoint is minimal on the actual current component
containing that endpoint. -/
public theorem PlanarCrosscutChainMinimizing.min_on_both_endpoint_components_at_step
    {D : Set ℂ} {cuts before after : List (ℂ × ℂ)} {p q : ℂ}
    (hOpen : IsOpen D) (hProper : ProperPlanarCrosscutChain D cuts)
    (hMin : PlanarCrosscutChainMinimizing D cuts)
    (hStep : cuts = before ++ (p,q) :: after) :
    let U := planarCrosscutDomain D before
    (∀ z ∈ connectedComponentIn Uᶜ p, dist p q ≤ dist z q) ∧
      (∀ z ∈ connectedComponentIn Uᶜ q, dist q p ≤ dist z p) := by
  intro U
  have hU : IsOpen U := isOpen_prefix_crosscutDomain hOpen before
  have cut : ProperPlanarCrosscut U p q := by
    rw [hStep] at hProper
    exact hProper.at_step
  have hp : p ∈ Uᶜ := fun hpU ↦ cut.left_frontier.2 (hU.interior_eq.symm ▸ hpU)
  have hq : q ∈ Uᶜ := fun hqU ↦ cut.right_frontier.2 (hU.interior_eq.symm ▸ hqU)
  have hMin' := hMin before after p q hStep
  refine ⟨fun z hz ↦ hMin' z hz q ⟨hq,cut.different_components⟩, ?_⟩
  intro z hz
  have hOther : z ∉ connectedComponentIn Uᶜ p := by
    intro hz'
    have he := (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm
    exact cut.different_components (he ▸ mem_connectedComponentIn hq)
  simpa only [dist_comm] using
    hMin' p (mem_connectedComponentIn hp) z ⟨connectedComponentIn_subset _ _ hz,hOther⟩

/-- An actual regular local scalar level in the complex plane admits
a two-sided regular germ. The returned open parameter neighborhood
maps into the original score patch and lies on the original level. -/
public theorem exists_two_sided_complex_regular_level_germ
    {V : Set ℂ} (hV : IsOpen V) {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f V)
    {p : ℂ} (hp : p ∈ V) (hReg : fderiv ℝ f p ≠ 0) :
    ∃ (γ : ℝ → ℂ) (v : ℂ) (G : Set ℝ),
      IsOpen G ∧ (0 : ℝ) ∈ G ∧ ContinuousOn γ G ∧ HasDerivAt γ v 0 ∧
        γ 0 = p ∧ v ≠ 0 ∧ ∀ t ∈ G, γ t ∈ V ∧ f (γ t) = f p := by
  let a := Complex.equivRealProdCLM
  let W : Set Plane := a.symm ⁻¹' V
  let F : Plane → ℝ := f ∘ a.symm
  have hW : IsOpen W := hV.preimage a.symm.continuous
  have hFW : ContDiffOn ℝ 1 F W := hf.comp a.symm.contDiff.contDiffOn (fun _ h ↦ h)
  have hpW : a p ∈ W := by
    change a.symm (a p) ∈ V
    rwa [a.symm_apply_apply]
  have hFp : DifferentiableAt ℝ f p := (hf.contDiffAt (hV.mem_nhds hp)).differentiableAt one_ne_zero
  have hDF : fderiv ℝ F (a p) = (fderiv ℝ f p).comp (a.symm : Plane →L[ℝ] ℂ) := by
    have hh : HasFDerivAt f (fderiv ℝ f p) (a.symm (a p)) := by
      rw [a.symm_apply_apply]
      exact hFp.hasFDerivAt
    exact (hh.comp (a p) a.symm.hasFDerivAt).fderiv
  have hFReg : fderiv ℝ F (a p) ≠ 0 := by
    rw [hDF]
    intro h
    apply hReg
    apply ContinuousLinearMap.ext
    intro x
    have hx := DFunLike.congr_fun h (a x)
    change fderiv ℝ f p (a.symm (a x)) = 0 at hx
    simpa only [a.symm_apply_apply,zero_apply] using hx
  obtain ⟨e,heP,heW,heC,heInv,hRead⟩ :=
    exists_regular_product_chart one_ne_zero hW hFW hpW hFReg
  let z := e (a p)
  let axis : ℝ → Plane := fun t ↦ (z.1,z.2+t)
  let G := axis ⁻¹' e.target
  let γ : ℝ → ℂ := a.symm ∘ e.symm ∘ axis
  have hz : z ∈ e.target := e.map_source heP
  have hAxis0 : axis 0 = z := Prod.ext rfl (add_zero _)
  have hAxis : Continuous axis := continuous_const.prodMk (continuous_const.add continuous_id)
  have hG : IsOpen G := e.open_target.preimage hAxis
  have h0G : (0 : ℝ) ∈ G := show axis 0 ∈ e.target by rwa [hAxis0]
  have hΓC : ContinuousOn γ G := a.symm.continuous.continuousOn.comp
    (heInv.continuousOn.comp hAxis.continuousOn (fun _ h ↦ h)) (mapsTo_univ _ _)
  have hD : DifferentiableAt ℝ e.symm z :=
    (heInv.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt one_ne_zero
  have hE : DifferentiableAt ℝ e (e.symm z) := by
    rw [show e.symm z = a p from e.left_inv heP]
    exact (heC.contDiffAt (e.open_source.mem_nhds heP)).differentiableAt one_ne_zero
  have hDInj := (bijective_fderiv_symm_of_differentiableAt e hz hE hD).1
  have hA : HasDerivAt axis (0,1) 0 := by
    have hs := (hasDerivAt_id (0 : ℝ)).const_add z.2
    simpa only [id_eq] using (hasDerivAt_const (0 : ℝ) z.1).prodMk hs
  let d := fderiv ℝ e.symm z (0,1)
  have hΓ₀ : HasDerivAt (e.symm ∘ axis) d 0 :=
    hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 hA hAxis0.symm
  have hΓ : HasDerivAt γ (a.symm d) 0 := a.symm.hasFDerivAt.comp_hasDerivAt 0 hΓ₀
  have hpΓ : γ 0 = p := by
    change a.symm (e.symm (axis 0)) = p
    rw [hAxis0,show e.symm z = a p from e.left_inv heP,a.symm_apply_apply]
  refine ⟨γ,a.symm d,G,hG,h0G,hΓC,hΓ,hpΓ,?_ ,?_⟩
  · intro h
    have hd : d = 0 := a.symm.injective (h.trans (map_zero a.symm).symm)
    have h' : ((0,1) : Plane) = 0 :=
      hDInj (hd.trans (map_zero (fderiv ℝ e.symm z)).symm)
    have := congrArg Prod.snd h'
    norm_num at this
  · intro t ht
    have hSite : e.symm (axis t) ∈ e.source := e.map_target ht
    have hOrig : γ t ∈ V := (heW hSite).1
    have hEq₁ : F (e.symm (axis t)) = z.1 := by
      rw [← hRead _ hSite,e.right_inv ht]
    have hEq₂ : z.1 = F (a p) := hRead (a p) heP
    exact ⟨hOrig,hEq₁.trans (hEq₂.trans (congrArg f (a.symm_apply_apply p)))⟩

/-- At a regular original score, a minimizing cut is transverse to a
genuine two-sided zero curve and strictly enters the chosen sign of
that score. The minimum is taken in the current prefix component,
while the local sign/exclusion hypotheses concern the original face. -/
public theorem minimizing_crosscut_transverse_of_original_regular_score
    (before : List (ℂ × ℂ)) {D V : Set ℂ} (hV : IsOpen V) {z w : ℂ}
    (hzV : z ∈ V) (hzw : z ≠ w)
    (hChord : openSegment ℝ z w ⊆ planarCrosscutDomain D before)
    (hMin : ∀ x ∈ connectedComponentIn (planarCrosscutDomain D before)ᶜ z,
      dist z w ≤ dist x w)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f V) (hReg : fderiv ℝ f z ≠ 0)
    (hSide : ∀ a ∈ D ∩ V, f z ≤ f a)
    (hExcluded : ∀ a ∈ V, f a = f z → a ∉ D) :
    ∃ v : ℂ, v ≠ 0 ∧ ⟪w-z,v⟫_ℝ = 0 ∧
      fderiv ℝ f z v = 0 ∧ 0 < fderiv ℝ f z (w-z) := by
  obtain ⟨γ,v,G,hG,h0G,hΓC,hΓ,hpΓ,hv,hZero⟩ :=
    exists_two_sided_complex_regular_level_germ hV hf hzV hReg
  have hMaps : MapsTo γ G Dᶜ := fun t ht ↦
    hExcluded _ (hZero t ht).1 (hZero t ht).2
  have hComp := eventually_mem_crosscutPrefix_component_of_original_complement_curve
    before hG hΓC h0G hMaps
  rw [hpΓ] at hComp
  let g : ℂ → ℝ := fun a ↦ f a - f z
  have hDiff : HasFDerivAt g (fderiv ℝ f z) z :=
    ((hf.contDiffAt (hV.mem_nhds hzV)).differentiableAt one_ne_zero).hasFDerivAt.sub_const (f z)
  have hZero₀ : g z = 0 := sub_self _
  have hZero' : ∀ᶠ t in 𝓝 (0 : ℝ), g (γ t) = 0 :=
    (hG.eventually_mem h0G).mono fun t ht ↦ sub_eq_zero.mpr (hZero t ht).2
  have hPositive : ∀ᶠ a in 𝓝 z, a ∈ planarCrosscutDomain D before → 0 < g a := by
    filter_upwards [hV.eventually_mem hzV] with a haV ha
    have haD := (planarCrosscutDomain_subset_avoiding D before).1 ha
    exact sub_pos.mpr (lt_of_le_of_ne (hSide a ⟨haD,haV⟩)
      (fun h ↦ hExcluded a haV h.symm haD))
  exact ⟨v,hv,minimizing_crosscut_transverse_of_smooth_boundary Complex.finrank_real_complex hzw
    hChord hMin hΓ hpΓ hv hComp hDiff hZero₀ hReg hZero' hPositive⟩

/-- Both orientations of a selected minimum-retaining cut have the
same transversality certificate at an original regular score. -/
public theorem PlanarCrosscutChainMinimizing.transverse_at_original_regular_score_endpoint
    {D : Set ℂ} {cuts before after : List (ℂ × ℂ)} {p q z w : ℂ}
    (hOpen : IsOpen D) (hProper : ProperPlanarCrosscutChain D cuts)
    (hMin : PlanarCrosscutChainMinimizing D cuts)
    (hStep : cuts = before ++ (p,q) :: after)
    (hDir : (z,w) = (p,q) ∨ (z,w) = (q,p))
    {V : Set ℂ} (hV : IsOpen V) (hzV : z ∈ V)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f V) (hReg : fderiv ℝ f z ≠ 0)
    (hSide : ∀ a ∈ D ∩ V, f z ≤ f a)
    (hExcluded : ∀ a ∈ V, f a = f z → a ∉ D) :
    ∃ v : ℂ, v ≠ 0 ∧ ⟪w-z,v⟫_ℝ = 0 ∧
      fderiv ℝ f z v = 0 ∧ 0 < fderiv ℝ f z (w-z) := by
  have hM := hMin.min_on_both_endpoint_components_at_step hOpen hProper hStep
  have cut : ProperPlanarCrosscut (planarCrosscutDomain D before) p q := by
    rw [hStep] at hProper
    exact hProper.at_step
  have hUse (hzw : z ≠ w) (hChord : openSegment ℝ z w ⊆ planarCrosscutDomain D before)
      (hCmp : ∀ x ∈ connectedComponentIn (planarCrosscutDomain D before)ᶜ z,
        dist z w ≤ dist x w) :=
    minimizing_crosscut_transverse_of_original_regular_score before hV hzV hzw
      hChord hCmp hf hReg hSide hExcluded
  rcases hDir with h | h
  · cases h
    exact hUse cut.distinct cut.inside hM.1
  · cases h
    exact hUse cut.distinct.symm (openSegment_symm ℝ p q ▸ cut.inside) hM.2

/-- A selected minimizing cut cannot end at a transverse crossing of
two active original scores with the face in their chosen positive
sector. Both possible endpoint orientations are included. -/
public theorem PlanarCrosscutChainMinimizing.no_endpoint_at_two_original_active_scores
    {D : Set ℂ} {cuts before after : List (ℂ × ℂ)} {p q z w : ℂ}
    (hOpen : IsOpen D) (hProper : ProperPlanarCrosscutChain D cuts)
    (hMin : PlanarCrosscutChainMinimizing D cuts)
    (hStep : cuts = before ++ (p,q) :: after)
    (hDir : (z,w) = (p,q) ∨ (z,w) = (q,p))
    {V : Set ℂ} (hV : IsOpen V) (hzV : z ∈ V)
    {f g : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f V) (hg : ContDiffOn ℝ 1 g V)
    (hInd : LinearIndependent ℝ ![fderiv ℝ f z,fderiv ℝ g z])
    (hSide : ∀ a ∈ D ∩ V, f z ≤ f a ∧ g z ≤ g a)
    (hExcluded : ∀ a ∈ V, (f a = f z ∨ g a = g z) → a ∉ D) : False := by
  have hM := hMin.min_on_both_endpoint_components_at_step hOpen hProper hStep
  have cut : ProperPlanarCrosscut (planarCrosscutDomain D before) p q := by
    rw [hStep] at hProper
    exact hProper.at_step
  have hSub := (planarCrosscutDomain_subset_avoiding D before).1
  have hUse (hzw : z ≠ w) (hChord : openSegment ℝ z w ⊆ planarCrosscutDomain D before)
      (hCmp : ∀ x ∈ connectedComponentIn (planarCrosscutDomain D before)ᶜ z,
        dist z w ≤ dist x w) : False :=
    not_minimizing_at_two_active_scores hV hzV hzw hf hg hInd
      (fun a ha ↦ hSide a ⟨hSub ha.1,ha.2⟩)
      (fun a ha he haPrefix ↦ hExcluded a ha he (hSub haPrefix)) hChord hCmp
  rcases hDir with h | h
  · cases h
    exact hUse cut.distinct cut.inside hM.1
  · cases h
    exact hUse cut.distinct.symm (openSegment_symm ℝ p q ▸ cut.inside) hM.2

/-- In the actual complex coordinates of a face, two strictly inward
normal directions to the same regular score are positive multiples.
Their tangent witnesses may be independently parametrized. -/
public theorem positive_multiple_of_strict_score_normals
    {L : ℂ →L[ℝ] ℝ} {u₁ u₂ v₁ v₂ : ℂ}
    (hV₁ : v₁ ≠ 0) (hV₂ : v₂ ≠ 0) (hT₁ : L v₁ = 0) (hT₂ : L v₂ = 0)
    (hO₁ : ⟪u₁,v₁⟫_ℝ = 0) (hO₂ : ⟪u₂,v₂⟫_ℝ = 0)
    (hL₁ : 0 < L u₁) (hL₂ : 0 < L u₂) :
    ∃ c : ℝ, 0 < c ∧ u₂ = c • u₁ := by
  have hL : L ≠ 0 := by
    intro h
    rw [h,zero_apply] at hL₁
    exact (lt_irrefl _) hL₁
  have hTanScale : ∃ b : ℝ, b • v₁ = v₂ := by
    by_contra! nh
    have hLI := (LinearIndependent.pair_iff' hV₁).mpr nh
    have hSp := hLI.span_eq_top_of_card_eq_finrank (by simp [Complex.finrank_real_complex])
    have hKer : Submodule.span ℝ (range (![v₁,v₂] : Fin 2 → ℂ)) ≤ L.toLinearMap.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact hT₁
      · exact hT₂
    apply hL
    apply ContinuousLinearMap.ext
    intro x
    exact LinearMap.mem_ker.mp (hKer (hSp.symm ▸ Submodule.mem_top))
  obtain ⟨b,hb⟩ := hTanScale
  have hb₀ : b ≠ 0 := fun h ↦ hV₂ (by rw [← hb,h,zero_smul])
  have h₂₁ : ⟪u₂,v₁⟫_ℝ = 0 := by
    rw [← hb,real_inner_smul_right] at hO₂
    exact (mul_eq_zero.mp hO₂).resolve_left hb₀
  let c : ℝ := L u₂ / L u₁
  refine ⟨c,div_pos hL₂ hL₁,?_⟩
  have hD : L (u₂-c • u₁) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,show c = L u₂ / L u₁ from rfl,
      div_mul_cancel₀ _ hL₁.ne',sub_self]
  have hOrth : ⟪u₂-c • u₁,v₁⟫_ℝ = 0 := by
    rw [inner_sub_left,real_inner_smul_left,h₂₁,hO₁,mul_zero,sub_zero]
  by_contra h
  exact nonzero_directional_derivative_of_planar_normal Complex.finrank_real_complex
    (sub_ne_zero.mpr h) hV₁ hOrth hL hT₁ hD

/-- Two actual open segments with the same endpoint and strictly
positive multiples of a common displacement overlap. -/
public theorem not_disjoint_openSegments_of_positive_multiple {p q r : ℂ} {c : ℝ}
    (hc : 0 < c) (hEq : r-p = c • (q-p)) :
    ¬ Disjoint (openSegment ℝ p q) (openSegment ℝ p r) := by
  intro hDis
  let s : ℝ := 1 / (2*(1+c))
  let t : ℝ := s*c
  have hDen : 0 < 2*(1+c) := by positivity
  have hs₀ : 0 < s := one_div_pos.mpr hDen
  have hs₁ : s < 1 := (div_lt_iff₀ hDen).mpr (by linarith)
  have ht₀ : 0 < t := mul_pos hs₀ hc
  have ht₁ : t < 1 := by
    change (1 / (2*(1+c)))*c < 1
    rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ hDen]
    linarith
  have hMap : AffineMap.lineMap p q t = AffineMap.lineMap p r s := by
    rw [AffineMap.lineMap_apply_module',AffineMap.lineMap_apply_module',hEq,smul_smul]
  exact disjoint_left.mp hDis
    (lineMap_mem_openSegment ℝ p q (show t ∈ Ioo 0 1 from ⟨ht₀,ht₁⟩))
    (hMap.symm ▸ lineMap_mem_openSegment ℝ p r (show s ∈ Ioo 0 1 from ⟨hs₀,hs₁⟩))

/-- Two strictly inward cuts normal to the same regular original score
cannot have disjoint open parts when they share their endpoint. -/
public theorem not_disjoint_openSegments_of_strict_score_normals
    {p q r v₁ v₂ : ℂ} {L : ℂ →L[ℝ] ℝ}
    (hV₁ : v₁ ≠ 0) (hV₂ : v₂ ≠ 0) (hT₁ : L v₁ = 0) (hT₂ : L v₂ = 0)
    (hO₁ : ⟪q-p,v₁⟫_ℝ = 0) (hO₂ : ⟪r-p,v₂⟫_ℝ = 0)
    (hL₁ : 0 < L (q-p)) (hL₂ : 0 < L (r-p)) :
    ¬ Disjoint (openSegment ℝ p q) (openSegment ℝ p r) := by
  obtain ⟨c,hc,hEq⟩ := positive_multiple_of_strict_score_normals hV₁ hV₂ hT₁ hT₂ hO₁ hO₂ hL₁ hL₂
  exact not_disjoint_openSegments_of_positive_multiple hc hEq

/-- Two distinct stages cannot choose the same original regular score
endpoint in the same face. The two positive normal chords would have
overlapping open segments, whereas the later open segment avoids the
whole earlier segment. -/
public theorem PlanarCrosscutChainMinimizing.no_shared_original_regular_score_endpoint
    {D : Set ℂ} {cuts olderBefore olderAfter laterBefore laterAfter : List (ℂ × ℂ)}
    {p₀ q₀ p₁ q₁ z w₀ w₁ : ℂ}
    (hOpen : IsOpen D) (hProper : ProperPlanarCrosscutChain D cuts)
    (hMin : PlanarCrosscutChainMinimizing D cuts)
    (hOld : cuts = olderBefore ++ (p₀,q₀) :: olderAfter)
    (hNew : cuts = laterBefore ++ (p₁,q₁) :: laterAfter)
    (hEarlier : (p₀,q₀) ∈ laterBefore)
    (hOldDir : (z,w₀) = (p₀,q₀) ∨ (z,w₀) = (q₀,p₀))
    (hNewDir : (z,w₁) = (p₁,q₁) ∨ (z,w₁) = (q₁,p₁))
    {V : Set ℂ} (hV : IsOpen V) (hzV : z ∈ V)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f V) (hReg : fderiv ℝ f z ≠ 0)
    (hSide : ∀ a ∈ D ∩ V, f z ≤ f a)
    (hExcluded : ∀ a ∈ V, f a = f z → a ∉ D) : False := by
  obtain ⟨v₀,hV₀,hO₀,hT₀,hL₀⟩ := hMin.transverse_at_original_regular_score_endpoint hOpen hProper
    hOld hOldDir hV hzV hf hReg hSide hExcluded
  obtain ⟨v₁,hV₁,hO₁,hT₁,hL₁⟩ := hMin.transverse_at_original_regular_score_endpoint hOpen hProper
    hNew hNewDir hV hzV hf hReg hSide hExcluded
  have hOldSeg : openSegment ℝ z w₀ = openSegment ℝ p₀ q₀ := by
    rcases hOldDir with h | h
    · cases h
      rfl
    · cases h
      exact openSegment_symm ℝ _ _
  have hNewSeg : openSegment ℝ z w₁ = openSegment ℝ p₁ q₁ := by
    rcases hNewDir with h | h
    · cases h
      rfl
    · cases h
      exact openSegment_symm ℝ _ _
  have hStep : ProperPlanarCrosscutChain D (laterBefore ++ (p₁,q₁) :: laterAfter) :=
    hNew ▸ hProper
  have hAway := hStep.openSegment_avoids_earlier.2 (p₀,q₀) hEarlier
  apply not_disjoint_openSegments_of_strict_score_normals hV₀ hV₁ hT₀ hT₁ hO₀ hO₁ hL₀ hL₁
  rw [hOldSeg,hNewSeg]
  exact hAway.symm.mono_left (openSegment_subset_segment ℝ _ _)

end LeanGeometry.Ilmanen1995
