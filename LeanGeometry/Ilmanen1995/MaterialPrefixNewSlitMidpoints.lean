module

public import LeanGeometry.Ilmanen1995.MaterialPrefixInternalCatalogLimits
public import LeanGeometry.Ilmanen1995.MaterialSlitSignedOrientation

/-! # The two shores at an interior mark on a newly inserted material slit -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open AffineMap Filter Function Metric Set Topology

local notation "I" => Icc (0 : ℝ) 1
local notation "I°" => Ioo (0 : ℝ) 1
local notation "Plane" => ℝ × ℝ

variable {M ι : Type*} [TopologicalSpace M] {U V : Set M}
  (F : MaterialFaceSlitFamily U) (α : ι → ℝ → M)
  {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
  (f : ConnectedComponents ↥U)

include data in
/-- At an interior point of the new slit, the successor face locally has
exactly its two physical shores. Every refined segment of this slit uses
the same signs, even at a mark where a future incision will meet it. -/
public theorem exists_centered_prefix_succ_banks_interior_slit [LocallyConnectedSpace M]
    (hU : IsOpen U) (k : Fin (F.cuts f).length) {s : ℝ} (hs : s ∈ I°) :
    ∃ Q : MaterialCenteredBankFamily (F.prefixFace f (k.val+1)) (F.path ⟨f,k⟩ s) Bool,
      ∀ (l : Fin (n (Sum.inr ⟨f,k⟩))) (b : Bool),
        Q.banks.bank b = Q.banks.window ∩ F.refinedSlitSignedSide α p f ⟨k,l⟩ b := by
  let a := ((F.cuts f)[k.val]).1
  let z := ((F.cuts f)[k.val]).2
  let c := F.chart f
  let A := F.prefixFace f k.val
  let x := F.path ⟨f,k⟩ s
  have hxOpen : x ∈ F.path ⟨f,k⟩ '' I° := mem_image_of_mem _ hs
  have hxA : x ∈ A := by
    refine ⟨F.open_path_subset_face ⟨f,k⟩ hxOpen,?_⟩
    intro hx
    obtain ⟨d,hd⟩ := mem_iUnion.mp hx
    exact disjoint_left.mp (F.disjoint_open_path_closed_path_of_earlier f d.property) hxOpen hd
  have hAZ : a ≠ z := by
    intro h
    have hEq : (⟨0,by norm_num⟩ : I) = ⟨1,by norm_num⟩ := (F.embedding f k).injective (by
      change c.symm (lineMap a z 0) = c.symm (lineMap a z 1)
      simpa only [lineMap_apply_zero,lineMap_apply_one] using congrArg c.symm h)
    exact zero_ne_one (congrArg Subtype.val hEq)
  let L : Plane ≃ₜ ℂ := Complex.equivRealProdCLM.symm.toHomeomorph.trans
    ((Homeomorph.mulRight₀ (z-a) (sub_ne_zero.mpr hAZ.symm)).trans (Homeomorph.addLeft a))
  let e : OpenPartialHomeomorph Plane M := L.transOpenPartialHomeomorph c.symm
  have hLine (t : ℝ) : L (t,0) = lineMap a z t := by
    change a + Complex.equivRealProdCLM.symm (t,0) * (z-a) = _
    rw [Complex.equivRealProdCLM_symm_apply,lineMap_apply_module']
    simp [Complex.real_smul,add_comm]
  have hRead (y : M) : (e.symm y).2 = ((c y-a)/(z-a)).im := by
    change ((-a + c y) * (z-a)⁻¹).im = _
    rw [add_comm (-a),← sub_eq_add_neg,div_eq_mul_inv]
  have hS (t : ℝ) (ht : t ∈ I) : (t,0) ∈ e.source := by
    change L (t,0) ∈ c.target
    rw [hLine]
    exact F.segment_target f k (lineMap_mem_segment ℝ a z ht)
  have hEx (t : ℝ) : e (t,0) = F.path ⟨f,k⟩ t := by
    change c.symm (L (t,0)) = c.symm (lineMap a z t)
    rw [hLine]
  have hNear : e.source ∩ (e ⁻¹' A ∩ Prod.fst ⁻¹' I°) ∈ 𝓝 ((s,0) : Plane) :=
    inter_mem (e.open_source.mem_nhds (hS s (Ioo_subset_Icc_self hs)))
      (inter_mem ((e.continuousAt (hS s (Ioo_subset_Icc_self hs))).preimage_mem_nhds
        ((F.isOpen_prefixFace f hU k.val).mem_nhds (hEx s ▸ hxA)))
        ((isOpen_Ioo.preimage continuous_fst).mem_nhds hs))
  obtain ⟨r,hr,hSmall⟩ := Metric.mem_nhds_iff.mp hNear
  have hQ : ball (s,0) r ⊆ e.source := hSmall.trans inter_subset_left
  have hAxis (w : Plane) (hw : w ∈ ball (s,0) r) :
      e w ∈ F.path ⟨f,k⟩ '' I ↔ w.2 = 0 := by
    constructor
    · rintro ⟨t,ht,he⟩
      exact (congrArg Prod.snd (e.injOn (hS t ht) (hQ hw) ((hEx t).trans he))).symm
    · intro h
      refine ⟨w.1,Ioo_subset_Icc_self (hSmall hw).2.2,?_⟩
      rw [← hEx,show (w.1,0) = w from Prod.ext rfl h.symm]
  have hCut (w : Plane) (hw : w ∈ ball (s,0) r) :
      e w ∈ F.prefixFace f (k.val+1) ↔ w.2 ≠ 0 := by
    rw [F.prefixFace_succ_eq_sdiff f k,Set.mem_sdiff,hAxis w hw]
    exact and_iff_right (show e w ∈ F.prefixFace f k.val from (hSmall hw).2.1)
  obtain ⟨Q,_,hBank⟩ := exists_centered_banks_of_horizontal_axis e s r hr hQ hCut
  have hSign (l : Fin (n (Sum.inr ⟨f,k⟩))) (b : Bool) :
      e.symm ⁻¹' slitUpperLowerHalfPlane b = F.refinedSlitSignedSide α p f ⟨k,l⟩ b := by
    ext y
    rw [(F.refinedSlitSignedSide_read_at_original_endpoints α p f data ⟨k,l⟩ b y).1]
    cases b <;> simp [slitUpperLowerHalfPlane,hRead,c,a,z]
  exact (hEx s) ▸ ⟨Q,fun l b ↦ (hBank b).trans (congrArg (Q.banks.window ∩ ·) (hSign l b))⟩

local notation "Γ" => Sum.elim α F.path
local notation "Edge" => Σ i, Fin (n i)
local notation "K" => RefinedSlitIndex F (n := n) f
set_option quotPrecheck false in
local notation "emb" => fun (d : K) ↦ (⟨Sum.inr ⟨f,d.1⟩,d.2⟩ : Edge)
local notation "Shore" => F.RefinedBoundaryOpenShore α p f

variable (depth : ConnectedComponents ↥U → ℕ)

/-- The named signed shore of an actual active refined slit edge, with its
original label and unchanged parameter. -/
@[expose] public def retainedNativeSlitShore (d : K) (b : Bool) (hd : d.1.val < depth f) :
    F.RetainedBoundaryShore depth (fun s : F.RefinedBoundaryOpenShore α p f ↦ Sigma.fst s) :=
  ⟨⟨emb d,⟨some b,⟨d.1,rfl⟩⟩⟩,⟨⟨Sum.inr ⟨⟨f,d.1⟩,hd⟩,d.2⟩,rfl⟩⟩

section

variable [T2Space M] [LocallyConnectedSpace M] [Finite ι] [Finite (ConnectedComponents ↥U)]
  (hU : IsOpen U) (hOutside : ∀ i, Disjoint (α i '' I) U)
  (L : F.RefinedBoundaryOpenShore α p f → unitInterval →
    ↥(MaterialCutOpen.boundary (F.finalFace f)))
  (P : MaterialCutOpen.RetainedBoundaryPresentation (F.prefixFace f (depth f)) (F.finalFace f)
    ((⋃ i, α i '' Icc (0 : ℝ) 1) ∪ F.prefixSlitCarrier depth))
  (hRead : ∀ s t, (L s t).val.project.val =
    periodicGraphEdgePath (Sum.elim α F.path) p s.1 t.val)

local notation "B" => F.prefixFace f (depth f)
local notation "Full" => F.finalFace f
local notation "edge" => fun s : Shore ↦ Sigma.fst s
local notation "N₀" => comap (Subtype.val : I° → ℝ) (𝓝 (0 : ℝ))

include data in
set_option maxHeartbeats 750000 in
/-- The canonical retained closed catalogue agrees, at every interior mark
on the newly activated slit, with its two actual signed successor visits.
It identifies consecutive endpoints on the same side and separates the two
opposite signed visits even when a later cut meets the mark. -/
public theorem exists_retained_newSlit_interiorMark_visits
    (hL : ∀ s, Continuous (L s))
    (hNative : ∀ (d : K) (b : Bool) (t : I°),
      (L ⟨emb d,⟨some b,⟨d.1,rfl⟩⟩⟩ (MaterialCutOpen.openUnitParam t)).val =
        F.refinedSlitOpenEdgeLift α data hU hOutside f d b (F.refinedSlitParameter α data f d t))
    (hLocal : ∀ x : ↥(closure Full), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily B x.val ι))
    (hCanonical : ∀ w, (P.map w).val =
      MaterialCutOpen.forgetCuts (F.finalFace_subset_prefixFace f (depth f)) hLocal w.val.val)
    (k : Fin (F.cuts f).length) (hDepth : depth f = k.val+1) {t₀ : ℝ} (ht₀ : t₀ ∈ I°) :
    ∃ v : Bool → ↥(MaterialCutOpen.boundary B), Injective v ∧
      (∀ b, (v b).val.project.val = F.path ⟨f,k⟩ t₀) ∧
      (∀ z : ↥(MaterialCutOpen.boundary B), z.val.project.val = F.path ⟨f,k⟩ t₀ → z ∈ range v) ∧
      ∀ (l : Fin (n (Sum.inr ⟨f,k⟩))) (e b : Bool),
        periodicEdgeEndpoint Γ p (emb ⟨k,l⟩,e) = F.path ⟨f,k⟩ t₀ →
        F.retainedBoundaryShoreLift f depth α data P edge L hRead
          (F.retainedNativeSlitShore α (p := p) f depth ⟨k,l⟩ b (hDepth ▸ Nat.lt_succ_self _))
          (if e then 1 else 0) = v b := by
  let x := F.path ⟨f,k⟩ t₀
  let R := F.retainedBoundaryShoreLift f depth α data P edge L hRead
  let hSub := F.finalFace_subset_prefixFace f (depth f)
  let G := MaterialCutOpen.forgetCuts hSub hLocal
  let _ : T2Space (MaterialCutOpen B) := MaterialCutOpen.t2Space
  let _ : NeBot N₀ := materialShoreOutgoingFilter_neBot
  have hQ : ∃ Q : MaterialCenteredBankFamily B x Bool,
      ∀ (l : Fin (n (Sum.inr ⟨f,k⟩))) (b : Bool),
        Q.banks.bank b = Q.banks.window ∩ F.refinedSlitSignedSide α p f ⟨k,l⟩ b := by
    rw [hDepth]
    exact F.exists_centered_prefix_succ_banks_interior_slit α data f hU k ht₀
  obtain ⟨Q,hQ⟩ := hQ
  have hxCl : x ∈ closure B := by
    apply closure_mono _ (Q.approaches false)
    exact (subset_iUnion Q.banks.bank false).trans (Q.banks.union_bank ▸ inter_subset_right)
  have hxFr : x ∈ frontier B := by
    refine ⟨hxCl,fun hi ↦ ?_⟩
    have hxB : x ∈ B := interior_subset hi
    rw [hDepth,F.prefixFace_succ_eq_sdiff f k] at hxB
    exact hxB.2 (mem_image_of_mem _ (Ioo_subset_Icc_self ht₀))
  let v (b : Bool) : ↥(MaterialCutOpen.boundary B) :=
    ⟨⟨⟨x,hxCl⟩,MaterialBankGerm.ofBank Q b⟩,hxFr⟩
  refine ⟨v,?_,fun _ ↦ rfl,?_,?_⟩
  · intro b₁ b₂ h
    exact (MaterialBankGerm.equivBank Q).injective (by
      simpa only [MaterialBankGerm.equivBank_apply] using
        eq_of_heq (MaterialCutOpen.mk.inj (congrArg Subtype.val h)).2)
  · intro z hz
    let equiv := MaterialCutOpen.projectFiberEquivBank ⟨x,hxCl⟩ Q
    obtain ⟨b,hb⟩ := equiv.symm.surjective ⟨z.val,Subtype.ext hz⟩
    exact ⟨b,Subtype.ext ((MaterialCutOpen.projectFiberEquivBank_symm_apply ⟨x,hxCl⟩ Q b).symm.trans
      (congrArg Subtype.val hb))⟩
  intro l e b hEnd
  let d : K := ⟨k,l⟩
  let w := F.retainedNativeSlitShore α (p := p) f depth d b (hDepth ▸ Nat.lt_succ_self _)
  let τ : unitInterval := if e then 1 else 0
  let ψ (t : I°) := MaterialCutOpen.openUnitParam (materialShoreOutgoingParam e t)
  have hBase : Tendsto MaterialCutOpen.openUnitParam N₀ (𝓝 (0 : unitInterval)) := by
    apply tendsto_subtype_rng.mpr
    exact tendsto_comap
  have hParam : Tendsto ψ N₀ (𝓝 τ) := by
    cases e
    · exact hBase
    · simp only [ψ,τ,ite_true,openUnitParam_materialShoreOutgoingParam_true]
      have h := (unitInterval.symmHomeomorph.continuous.tendsto (0 : unitInterval)).comp hBase
      change Tendsto (fun t ↦ unitInterval.symm (MaterialCutOpen.openUnitParam t)) N₀
        (𝓝 (unitInterval.symm (0 : unitInterval))) at h
      rwa [unitInterval.symm_zero] at h
  let u (t : I°) := (R w (ψ t)).val
  have hu : Tendsto u N₀ (𝓝 (R w τ).val) :=
    ((continuous_subtype_val.comp
      (F.continuous_retainedBoundaryShoreLift f depth α data P edge L hRead hL w)).tendsto τ).comp hParam
  have hProj : (R w τ).val.project.val = x := by
    rw [F.retainedBoundaryShoreLift_project f depth α data P edge L hRead]
    change periodicGraphEdgePath Γ p (emb d) τ.val = x
    cases e
    · exact (data.ends (emb d)).1.trans hEnd
    · exact (data.ends (emb d)).2.trans hEnd
  have hPhys : Tendsto (fun t ↦ (u t).project.val) N₀ (𝓝 x) :=
    hProj ▸ ((continuous_subtype_val.comp MaterialCutOpen.continuous_project).tendsto _).comp hu
  have hOn : ∀ᶠ t in N₀, (u t).side.IsOn (Q.banks.bank b) := by
    filter_upwards [hPhys.eventually (Q.banks.isOpen_window.mem_nhds Q.banks.mem_window)] with t ht
    let j := materialShoreOutgoingParam e t
    let y := F.refinedSlitParameter α data f d j
    let q := F.refinedSlitOpenEdgeLift α data hU hOutside f d b y
    have hURead : u t = G q := by
      change (P.map (F.retainedBoundaryFineShore f depth α data edge L hRead w (ψ t))).val = G q
      rw [hCanonical]
      exact congrArg G (hNative d b j)
    have hy : y.val ∈ Q.banks.window := by
      change (u t).project.val ∈ Q.banks.window at ht
      simpa only [hURead,G,MaterialCutOpen.forgetCuts_project_val,q,
        MaterialFaceSlitFamily.refinedSlitOpenEdgeLift_project] using ht
    rw [hURead]
    apply (MaterialCutOpen.forgetCuts_isOn_bank_iff hSub hLocal q Q.banks hy b).mpr
    change (F.refinedSlitGermEquiv α data hU hOutside f d y b).IsOn (Q.banks.bank b)
    rw [hQ l b, F.refinedSlitGermEquiv_isOn_iff α data hU hOutside f d y b]
    have hNear : ∀ᶠ z in 𝓝 y.val, z ∈ Q.banks.window := Q.banks.isOpen_window.mem_nhds hy
    exact hNear.mono fun _ hW hS ↦ ⟨hW,hS⟩
  have hv : Tendsto u N₀ (𝓝 (v b).val) :=
    MaterialCutOpen.tendsto_of_eventually_on_centered_bank ⟨x,hxCl⟩ Q b
      (tendsto_subtype_rng.mpr hPhys) hOn
  exact Subtype.ext (tendsto_nhds_unique hu hv)

include data in
set_option maxHeartbeats 750000 in
/-- At two consecutive refined edges of the newly active physical slit,
the signed terminal shore and the signed initial shore meet exactly when
their original slit signs agree. -/
public theorem retained_newSlit_consecutive_endpoints_eq_iff
    (hL : ∀ s, Continuous (L s))
    (hNative : ∀ (d : K) (b : Bool) (t : I°),
      (L ⟨emb d,⟨some b,⟨d.1,rfl⟩⟩⟩ (MaterialCutOpen.openUnitParam t)).val =
        F.refinedSlitOpenEdgeLift α data hU hOutside f d b (F.refinedSlitParameter α data f d t))
    (hLocal : ∀ x : ↥(closure Full), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily B x.val ι))
    (hCanonical : ∀ w, (P.map w).val =
      MaterialCutOpen.forgetCuts (F.finalFace_subset_prefixFace f (depth f)) hLocal w.val.val)
    (k : Fin (F.cuts f).length) (hDepth : depth f = k.val+1)
    (l r : Fin (n (Sum.inr ⟨f,k⟩))) (hAdj : l.succ = r.castSucc) (b c : Bool) :
    let R := F.retainedBoundaryShoreLift f depth α data P edge L hRead
    R (F.retainedNativeSlitShore α (p := p) f depth ⟨k,l⟩ b (hDepth ▸ Nat.lt_succ_self _)) 1 =
      R (F.retainedNativeSlitShore α (p := p) f depth ⟨k,r⟩ c (hDepth ▸ Nat.lt_succ_self _)) 0 ↔ b = c := by
  intro R
  let i : ι ⊕ F.Cut := Sum.inr ⟨f,k⟩
  let t₀ := p i l.succ
  have hOrd := data.ordered i
  have ht₀ : t₀ ∈ I° := by
    constructor
    · rw [← hOrd.2.2.1]
      exact hOrd.2.1 (Fin.pos_iff_ne_zero.mpr (Fin.succ_ne_zero l))
    · rw [← hOrd.2.2.2]
      apply hOrd.2.1
      rw [hAdj]
      exact Fin.castSucc_lt_last r
  obtain ⟨v,hv,_,_,hReadV⟩ := F.exists_retained_newSlit_interiorMark_visits
    α data f depth hU hOutside L P hRead hL hNative hLocal hCanonical k hDepth ht₀
  have hl : periodicEdgeEndpoint Γ p (emb ⟨k,l⟩,true) = F.path ⟨f,k⟩ t₀ := rfl
  have hr : periodicEdgeEndpoint Γ p (emb ⟨k,r⟩,false) = F.path ⟨f,k⟩ t₀ := by
    change F.path ⟨f,k⟩ (p i r.castSucc) = F.path ⟨f,k⟩ t₀
    rw [← hAdj]
  change F.retainedBoundaryShoreLift f depth α data P edge L hRead _ 1 =
    F.retainedBoundaryShoreLift f depth α data P edge L hRead _ 0 ↔ b = c
  have hLeft := hReadV l true b hl
  have hRight := hReadV r false c hr
  rw [show (if true then (1 : unitInterval) else 0) = 1 by rfl] at hLeft
  rw [show (if false then (1 : unitInterval) else 0) = 0 by rfl] at hRight
  rw [hLeft,hRight]
  exact hv.eq_iff

end

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
