module

public import LeanGeometry.Ilmanen1995.PeriodicCollarSubdivision
public import Mathlib.Topology.Homeomorph.Quotient
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import all LeanGeometry.Ilmanen1995.PolygonChordRefinement
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.ContinuousMap.Basic

/-! # Compact cut-open material patches around finitely many actual rays -/

namespace LeanGeometry.Ilmanen1995

open Function Metric Set Topology

local notation "S¹" => AddCircle (1 : ℝ)
local notation "π₁" => ((↑) : ℝ → S¹)
local notation "I" => Icc (0 : ℝ) 1

/-- Measure the phase of a ray counterclockwise from the chosen unit
material direction. The map is a rotation of the usual angle circle. -/
public noncomputable def slitRayDirection (base : Circle) : S¹ ≃ₜ Circle :=
  (AddCircle.homeomorphCircle one_ne_zero).trans (Homeomorph.mulLeft base)

/-- The actual radial traces, from the origin, of the indicated phases
up to the prescribed radius. -/
@[expose] public noncomputable def slitRadialRays (base : Circle) (r : ℝ) (A : Set S¹) : Set ℂ :=
  (fun z : ℝ × S¹ ↦ z.1 • ((slitRayDirection base z.2 : Circle) : ℂ)) '' (Icc 0 r ×ˢ A)

/-- The closed sector swept by the actual rays of an angular interval. -/
@[expose] public noncomputable def slitClosedRadialSector (base : Circle) (r a b : ℝ) : Set ℂ :=
  slitRadialRays base r (π₁ '' Icc a b)

private theorem slitRadialRays_mono (base : Circle) (r : ℝ) {A B : Set S¹} (h : A ⊆ B) :
    slitRadialRays base r A ⊆ slitRadialRays base r B :=
  Set.image_mono (prod_mono_right h)

private theorem slitRadialRays_zero_mem (base : Circle) {r : ℝ} (hr : 0 ≤ r) {A : Set S¹}
    (hA : A.Nonempty) : 0 ∈ slitRadialRays base r A := by
  obtain ⟨θ,hθ⟩ := hA
  exact ⟨(0,θ),⟨⟨le_rfl,hr⟩,hθ⟩,zero_smul _ _⟩

private theorem slitRadialRays_subset_closedBall (base : Circle) (r : ℝ) (A : Set S¹) :
    slitRadialRays base r A ⊆ closedBall (0 : ℂ) r := by
  rintro _ ⟨⟨ρ,θ⟩,⟨hρ,_⟩,rfl⟩
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hρ.1,Circle.norm_coe,mul_one]
  exact hρ.2

private theorem isCompact_slitRadialRays (base : Circle) (r : ℝ) {A : Set S¹}
    (hA : IsCompact A) : IsCompact (slitRadialRays base r A) := by
  apply (isCompact_Icc.prod hA).image
  exact continuous_fst.smul ((continuous_subtype_val.comp (slitRayDirection base).continuous).comp continuous_snd)

/-- A nonzero physical point common to two radial patches has the same
radius and phase in the two parametrizations. The origin is recovered
separately, including when their phase sets are disjoint. -/
public theorem slitRadialRays_inter (base : Circle) {r : ℝ} (hr : 0 ≤ r)
    {A B : Set S¹} (hA : A.Nonempty) (hB : B.Nonempty) :
    slitRadialRays base r A ∩ slitRadialRays base r B =
      {0} ∪ slitRadialRays base r (A ∩ B) := by
  apply subset_antisymm
  · intro z hz
    by_cases h0 : z = 0
    · exact Or.inl h0
    · right
      obtain ⟨⟨ρ,θ⟩,⟨hρ,hθ⟩,he⟩ := hz.1
      obtain ⟨⟨σ,φ⟩,⟨hσ,hφ⟩,hf⟩ := hz.2
      have e₁ : ρ • ((slitRayDirection base θ : Circle) : ℂ) = z := he
      have e₂ : σ • ((slitRayDirection base φ : Circle) : ℂ) = z := hf
      have hρσ : ρ = σ := by
        have h := congrArg norm (e₁.trans e₂.symm)
        simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hρ.1,abs_of_nonneg hσ.1,
          Circle.norm_coe,mul_one] using h
      have hρ₀ : ρ ≠ 0 := by
        intro h
        exact h0 (e₁.symm.trans (h.symm ▸ zero_smul ℝ ((slitRayDirection base θ : Circle) : ℂ)))
      have hPhase : θ = φ := (slitRayDirection base).injective (Circle.coe_injective
        (smul_right_injective ℂ hρ₀ (by simpa only [hρσ] using e₁.trans e₂.symm)))
      exact ⟨(ρ,θ),⟨hρ,hθ,hPhase.symm ▸ hφ⟩,he⟩
  · intro z hz
    rcases hz with h | h
    · change z = 0 at h
      subst z
      exact ⟨slitRadialRays_zero_mem base hr hA,slitRadialRays_zero_mem base hr hB⟩
    · exact ⟨slitRadialRays_mono base r inter_subset_left h,
        slitRadialRays_mono base r inter_subset_right h⟩

/-- Two genuine closed sectors over disjoint ordered phase intervals meet
exactly at the common origin or on their common endpoint rays. The
periodic seam between phases `0` and `1` is included. -/
public theorem slitClosedRadialSector_inter_eq_endpointRays (base : Circle) {r a b c d : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c) (hd : d ≤ 1)
    (hab : a ≤ b) (hcd : c ≤ d) (hOrder : b ≤ c ∨ d ≤ a) :
    slitClosedRadialSector base r a b ∩ slitClosedRadialSector base r c d =
      {0} ∪ slitRadialRays base r (({(a : S¹),(b : S¹)} : Set S¹) ∩ {(c : S¹),(d : S¹)}) := by
  unfold slitClosedRadialSector
  have hAB : (π₁ '' Icc a b).Nonempty := ⟨↑a,a,left_mem_Icc.mpr hab,rfl⟩
  have hCD : (π₁ '' Icc c d).Nonempty := ⟨↑c,c,left_mem_Icc.mpr hcd,rfl⟩
  rw [slitRadialRays_inter base hr hAB hCD,
    unitPeriodic_closedArcs_inter_eq_common_endpoints ha hb hc hd hab hcd hOrder]

private theorem phaseIntervals_ordered {m : ℕ} {nodes : Fin (m+1) → ℝ} (hMon : Monotone nodes)
    {i j : Fin m} (hij : i ≠ j) : nodes i.succ ≤ nodes j.castSucc ∨ nodes j.succ ≤ nodes i.castSucc := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact Or.inl (hMon (show i.succ ≤ j.castSucc from Nat.succ_le_of_lt h))
  · exact Or.inr (hMon (show j.succ ≤ i.castSucc from Nat.succ_le_of_lt h))

/-- Consecutive real intervals covering one turn give an exact physical
cover of the closed disk by the actual radial patches. -/
public theorem iUnion_slitClosedRadialSector_eq_closedBall (base : Circle) {r : ℝ} (hr : 0 ≤ r)
    {m : ℕ} (nodes : Fin (m+1) → ℝ) (hMon : StrictMono nodes)
    (hStart : nodes 0 = 0) (hEnd : nodes (Fin.last m) = 1) :
    (⋃ i : Fin m, slitClosedRadialSector base r (nodes i.castSucc) (nodes i.succ)) =
      closedBall (0 : ℂ) r := by
  have hm : 0 < m := by
    by_contra! h
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst m
    have h := hStart.symm.trans hEnd
    norm_num at h
  apply subset_antisymm
  · exact iUnion_subset fun _ ↦ slitRadialRays_subset_closedBall _ _ _
  · intro z hz
    by_cases hZ : z = 0
    · subst z
      let i : Fin m := ⟨0,hm⟩
      exact mem_iUnion.mpr ⟨i,slitRadialRays_zero_mem base hr
        ⟨↑(nodes i.castSucc),nodes i.castSucc,left_mem_Icc.mpr (hMon Fin.castSucc_lt_succ).le,rfl⟩⟩
    · let dir : Circle := ⟨NormedSpace.normalize z,mem_sphere_zero_iff_norm.mpr
        (NormedSpace.norm_normalize hZ)⟩
      let θ := (slitRayDirection base).symm dir
      let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
      have hFull : π₁ '' I = univ := by
        simpa only [zero_add] using (AddCircle.coe_image_Icc_eq (a := (0 : ℝ)) (p := (1 : ℝ)))
      obtain ⟨s,hs,hθ⟩ := hFull.symm ▸ (mem_univ θ)
      have hNodes : s ∈ Icc (nodes 0) (nodes (Fin.last m)) := by simpa only [hStart,hEnd] using hs
      obtain ⟨i,hi⟩ := parameter_in_closed_interval_cell hm nodes hMon hNodes
      have hDir : slitRayDirection base θ = dir := (slitRayDirection base).apply_symm_apply dir
      refine mem_iUnion.mpr ⟨i,(‖z‖,θ),⟨⟨norm_nonneg _,by simpa [dist_zero_right] using hz⟩,s,hi,hθ⟩,?_⟩
      change ‖z‖ • ((slitRayDirection base θ : Circle) : ℂ) = z
      rw [hDir]
      exact NormedSpace.norm_smul_normalize z

/-- The chart phases of the two endpoint rays of a sector, taken on the
circle so that the two period representatives of a ray agree. -/
@[expose] public def slitSectorEndpointPhases {m : ℕ} (nodes : Fin (m+1) → ℝ) (i : Fin m) : Set S¹ :=
  {(nodes i.castSucc : S¹),(nodes i.succ : S¹)}

/-- The closed cut-open banks in a compact portion of the real radial
chart. The tags retain distinct copies of the shared rays and origin. -/
public abbrev FiniteRadialSlitBanks (base : Circle) (r : ℝ) {m : ℕ}
    (nodes : Fin (m+1) → ℝ) (K : Set ℂ) :=
  Σ i : Fin m, ↥(K ∩ slitClosedRadialSector base r (nodes i.castSucc) (nodes i.succ))

/-- Glue equal coordinates in a single patch, or equal coordinates at the
origin or on an actual ray of two patches. The phases of a shared ray
come from the endpoints of the given true angular intervals. -/
@[expose] public noncomputable def finiteRadialSlitGlueRel
    {base : Circle} {r : ℝ} {m : ℕ} {nodes : Fin (m+1) → ℝ} {K : Set ℂ}
    (u v : FiniteRadialSlitBanks base r nodes K) : Prop :=
  u.2.val = v.2.val ∧ (u.1 = v.1 ∨ u.2.val ∈
    {0} ∪ slitRadialRays base r (slitSectorEndpointPhases nodes u.1 ∩ slitSectorEndpointPhases nodes v.1))

/-- The explicit endpoint-ray relation is complete for the actual
coincidences of the normalized radial patch coordinates. -/
public theorem finiteRadialSlitGlueRel_iff_coordinates
    {base : Circle} {r : ℝ} (hr : 0 ≤ r) {m : ℕ}
    {nodes : Fin (m+1) → ℝ} (hMon : Monotone nodes) (hStart : nodes 0 = 0) (hEnd : nodes (Fin.last m) = 1)
    {K : Set ℂ} (u v : FiniteRadialSlitBanks base r nodes K) :
    finiteRadialSlitGlueRel u v ↔ u.2.val = v.2.val := by
  refine ⟨And.left,fun he ↦ ⟨he,?_⟩⟩
  by_cases hij : u.1 = v.1
  · exact Or.inl hij
  · have hLo (i : Fin m) : 0 ≤ nodes i.castSucc := hStart ▸ hMon (Fin.zero_le _)
    have hHi (i : Fin m) : nodes i.succ ≤ 1 := hEnd ▸ hMon (Fin.le_last _)
    have hMid (i : Fin m) : nodes i.castSucc ≤ nodes i.succ := hMon Fin.castSucc_lt_succ.le
    have h := slitClosedRadialSector_inter_eq_endpointRays base hr
      (hLo u.1) (hHi u.1) (hLo v.1) (hHi v.1) (hMid u.1) (hMid v.1)
        (phaseIntervals_ordered hMon hij)
    exact Or.inr (h ▸ ⟨u.2.property.2,he.symm ▸ v.2.property.2⟩)

/-- The geometrically prescribed ray gluing is an equivalence relation. -/
@[expose] public noncomputable def finiteRadialSlitGlueSetoid
    (base : Circle) {r : ℝ} (hr : 0 ≤ r) {m : ℕ}
    (nodes : Fin (m+1) → ℝ) (hMon : Monotone nodes) (hStart : nodes 0 = 0)
    (hEnd : nodes (Fin.last m) = 1) (K : Set ℂ) : Setoid (FiniteRadialSlitBanks base r nodes K) :=
  ⟨finiteRadialSlitGlueRel,⟨
    fun u ↦ (finiteRadialSlitGlueRel_iff_coordinates hr hMon hStart hEnd u u).mpr rfl,
    fun h ↦ (finiteRadialSlitGlueRel_iff_coordinates hr hMon hStart hEnd _ _).mpr
      ((finiteRadialSlitGlueRel_iff_coordinates hr hMon hStart hEnd _ _).mp h).symm,
    fun hab hbc ↦ (finiteRadialSlitGlueRel_iff_coordinates hr hMon hStart hEnd _ _).mpr
      (((finiteRadialSlitGlueRel_iff_coordinates hr hMon hStart hEnd _ _).mp hab).trans
        ((finiteRadialSlitGlueRel_iff_coordinates hr hMon hStart hEnd _ _).mp hbc))⟩⟩

private theorem isCompact_slitBank (base : Circle) (r : ℝ) {a b : ℝ} {K : Set ℂ}
    (hK : IsCompact K) : IsCompact (K ∩ slitClosedRadialSector base r a b) :=
  hK.inter_right (isCompact_slitRadialRays base r
    (isCompact_Icc.image (AddCircle.continuous_mk' (1 : ℝ)))).isClosed

/-- Each closed bank is embedded in the material surface, with its own
copy of the shared rays. The compact region may be a disk or a closed
box inside the disk. -/
public theorem finiteRadialSlitBank_isClosedEmbedding
    {M : Type*} [TopologicalSpace M] [T2Space M] (e : OpenPartialHomeomorph ℂ M)
    (base : Circle) (r : ℝ) {m : ℕ} (nodes : Fin (m+1) → ℝ)
    {K : Set ℂ} (hK : IsCompact K) (hSource : K ⊆ e.source) (i : Fin m) :
    IsClosedEmbedding (fun z : ↥(K ∩ slitClosedRadialSector base r (nodes i.castSucc) (nodes i.succ)) ↦
      e z.val) := by
  let _ := isCompact_iff_compactSpace.mp
    (isCompact_slitBank base r (a := nodes i.castSucc) (b := nodes i.succ) hK)
  have hSub : K ∩ slitClosedRadialSector base r (nodes i.castSucc) (nodes i.succ) ⊆ e.source :=
    inter_subset_left.trans hSource
  exact (e.continuousOn.mono hSub).domRestrict.isClosedEmbedding fun u v h ↦
    Subtype.ext (e.injOn (hSub u.property) (hSub v.property) h)

/-- The physical coincidence relation in a material chart is exactly the
specified origin and endpoint-ray gluings. -/
public theorem finiteRadialSlit_material_eq_iff_glue
    {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph ℂ M)
    {base : Circle} {r : ℝ} (hr : 0 ≤ r) {m : ℕ} {nodes : Fin (m+1) → ℝ}
    (hMon : Monotone nodes) (hStart : nodes 0 = 0) (hEnd : nodes (Fin.last m) = 1)
    {K : Set ℂ} (hSource : K ⊆ e.source) (u v : FiniteRadialSlitBanks base r nodes K) :
    e u.2.val = e v.2.val ↔ finiteRadialSlitGlueRel u v := by
  rw [finiteRadialSlitGlueRel_iff_coordinates hr hMon hStart hEnd]
  exact ⟨e.injOn (hSource u.2.property.1) (hSource v.2.property.1),congrArg e⟩

/-- Gluing the genuinely closed material banks over an ordered period
along their determined rays recovers the full compact material region.
The map reads the actual material point of each tagged representative. -/
public theorem exists_finiteRadialSlitGlue_homeomorph
    {M : Type*} [TopologicalSpace M] [T2Space M] (e : OpenPartialHomeomorph ℂ M)
    (base : Circle) {r : ℝ} (hr : 0 ≤ r) {m : ℕ} (nodes : Fin (m+1) → ℝ)
    (hMon : StrictMono nodes) (hStart : nodes 0 = 0) (hEnd : nodes (Fin.last m) = 1)
    {K : Set ℂ} (hK : IsCompact K) (hRadius : K ⊆ closedBall (0 : ℂ) r) (hSource : K ⊆ e.source) :
    ∃ H : Quotient (finiteRadialSlitGlueSetoid base hr nodes hMon.monotone hStart hEnd K) ≃ₜ ↥(e '' K),
      ∀ u : FiniteRadialSlitBanks base r nodes K, (H (Quotient.mk _ u)).val = e u.2.val := by
  let _ : ∀ i : Fin m, CompactSpace ↥(K ∩ slitClosedRadialSector base r (nodes i.castSucc) (nodes i.succ)) :=
    fun i ↦ isCompact_iff_compactSpace.mp (isCompact_slitBank base r (a := nodes i.castSucc)
      (b := nodes i.succ) hK)
  let _ : CompactSpace (FiniteRadialSlitBanks base r nodes K) := inferInstanceAs (CompactSpace
    (Σ i : Fin m, ↥(K ∩ slitClosedRadialSector base r (nodes i.castSucc) (nodes i.succ))))
  let f (u : FiniteRadialSlitBanks base r nodes K) : ↥(e '' K) :=
    ⟨e u.2.val,mem_image_of_mem _ u.2.property.1⟩
  have hC : Continuous f := by
    apply continuous_sigma
    intro i
    exact ((e.continuousOn.mono (inter_subset_left.trans hSource)).domRestrict).subtype_mk _
  have hS : Surjective f := by
    rintro ⟨_,z,hz,rfl⟩
    have hCover := iUnion_slitClosedRadialSector_eq_closedBall base hr nodes hMon hStart hEnd
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hCover.symm ▸ hRadius hz)
    exact ⟨⟨i,⟨z,hz,hi⟩⟩,rfl⟩
  let g : C(FiniteRadialSlitBanks base r nodes K, ↥(e '' K)) := ⟨f,hC⟩
  have hRel (u v : FiniteRadialSlitBanks base r nodes K) :
      (finiteRadialSlitGlueSetoid base hr nodes hMon.monotone hStart hEnd K).r u v ↔ (Setoid.ker g).r u v := by
    refine (finiteRadialSlit_material_eq_iff_glue e hr hMon.monotone hStart hEnd hSource u v).symm.trans ?_
    exact ⟨fun h ↦ Subtype.ext h,fun h ↦ congrArg Subtype.val h⟩
  have hQ : IsQuotientMap g := Topology.IsQuotientMap.of_surjective_continuous hS hC
  exact ⟨(Homeomorph.Quotient.congrRight hRel).trans (hQ.homeomorph (f := g)),fun _ ↦ rfl⟩

/-- Over the center, the cut-open banks carry exactly one distinct copy
for each sector, even when several slits share the material point. -/
@[expose] public noncomputable def finiteRadialSlitCenterFiber
    {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph ℂ M)
    (base : Circle) {r : ℝ} (hr : 0 ≤ r) {m : ℕ} (nodes : Fin (m+1) → ℝ)
    (hMon : Monotone nodes) {K : Set ℂ} (hK0 : (0 : ℂ) ∈ K) (hSource : K ⊆ e.source) :
    Fin m ≃ {u : FiniteRadialSlitBanks base r nodes K // e u.2.val = e 0} := by
  let origin (i : Fin m) : FiniteRadialSlitBanks base r nodes K :=
    ⟨i,⟨0,hK0,⟨(0,↑(nodes i.castSucc)),⟨⟨le_rfl,hr⟩,
      nodes i.castSucc,left_mem_Icc.mpr (hMon Fin.castSucc_lt_succ.le),rfl⟩,zero_smul _ _⟩⟩⟩
  refine ⟨fun i ↦ ⟨origin i,rfl⟩,fun u ↦ u.val.1,fun _ ↦ rfl,?_⟩
  rintro ⟨⟨i,z⟩,hz⟩
  have hz0 : z.val = 0 := e.injOn (hSource z.property.1) (hSource hK0) hz
  exact Subtype.ext (congrArg (Sigma.mk i) (Subtype.ext hz0.symm))

/-- The equivalence to the material center fiber preserves each bank tag. -/
public theorem finiteRadialSlitCenterFiber_tag
    {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph ℂ M)
    (base : Circle) {r : ℝ} (hr : 0 ≤ r) {m : ℕ} (nodes : Fin (m+1) → ℝ)
    (hMon : Monotone nodes) {K : Set ℂ} (hK0 : (0 : ℂ) ∈ K) (hSource : K ⊆ e.source)
    (i : Fin m) :
    (finiteRadialSlitCenterFiber e base hr nodes hMon hK0 hSource i).val.1 = i := rfl

end LeanGeometry.Ilmanen1995
