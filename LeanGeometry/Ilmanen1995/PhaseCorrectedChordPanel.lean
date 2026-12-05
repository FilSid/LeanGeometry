module

public import LeanGeometry.Ilmanen1995.RegularClosedPhaseInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Reparameterize the outer phase while keeping the actual planar chord -/

namespace LeanGeometry.Ilmanen1995

open Set Function Filter Topology
open scoped ContDiff

local notation "J" => Icc (0 : ℝ) 1
local notation "Square" => J ×ˢ J

/-- Pointwise C² extensions along the actual closed chord parameter
provide a single open neighborhood on which the normalized phase is C².
The inverse is regular on the entire closed interval. -/
public theorem exists_regular_closedPhaseInverse_of_contDiffAt
    {q : ℝ → ℝ} (hC : ∀ t ∈ J, ContDiffAt ℝ 2 q t)
    (hDeriv : ∀ t ∈ J, 0 < deriv q t) (h0 : q 0 = 0) (h1 : q 1 = 1) :
    ∃ (V : Set ℝ) (k : ℝ → ℝ), IsOpen V ∧ J ⊆ V ∧ ContDiffOn ℝ 2 k V ∧
      MapsTo k J J ∧ StrictMonoOn k J ∧
      k 0 = 0 ∧ k 1 = 1 ∧
      (∀ t ∈ J, 0 < deriv k t) ∧
      (∀ t ∈ J, q (k t) = t) ∧ (∀ t ∈ J, k (q t) = t) := by
  classical
  have hLocal (t : J) : ∃ W : Set ℝ, IsOpen W ∧ t.val ∈ W ∧ ContDiffOn ℝ 2 q W := by
    obtain ⟨U,hU,hDiff⟩ := (hC t.val t.property).contDiffOn (le_refl 2) (by norm_num)
    obtain ⟨W,hWU,hW,htW⟩ := mem_nhds_iff.mp hU
    exact ⟨W,hW,htW,hDiff.mono hWU⟩
  choose U hU htU hCU using hLocal
  let W := ⋃ t : J, U t
  have hW : IsOpen W := isOpen_iUnion hU
  have hJW : J ⊆ W := fun t ht ↦ mem_iUnion.mpr ⟨⟨t,ht⟩,htU ⟨t,ht⟩⟩
  have hCW : ContDiffOn ℝ 2 q W := by
    intro t ht
    obtain ⟨x,hx⟩ := mem_iUnion.mp ht
    exact ((hCU x t hx).contDiffAt ((hU x).mem_nhds hx)).contDiffWithinAt
  exact exists_regular_closedPhaseInverse hW hJW hCW hDeriv h0 h1

/-- Normalize the original outer phase without changing the region of
an actual annular panel. The original affine lower chord is fixed and
both oriented side traces are preserved pointwise. The reparameterized
map has an injective derivative on the entire closed square. -/
public theorem exists_phaseCorrected_closedChordPanel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : ℝ × ℝ → E} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hSq : Square ⊆ U)
    (hPC : ContDiffOn ℝ 2 P U)
    (hPE : IsClosedEmbedding (fun z : ↥Square ↦ P z.val))
    (hPD : ∀ z ∈ Square, Injective (fderiv ℝ P z))
    {q : ℝ → ℝ} (hqC : ∀ t ∈ J, ContDiffAt ℝ 2 q t)
    (hqD : ∀ t ∈ J, 0 < deriv q t) (hq0 : q 0 = 0) (hq1 : q 1 = 1)
    (upper : ℝ → E) (hUpper : ∀ t ∈ J, P (t,1) = upper (q t)) :
    ∃ (Q : ℝ × ℝ → E) (W : Set (ℝ × ℝ)),
      IsOpen W ∧ Square ⊆ W ∧ ContDiffOn ℝ 2 Q W ∧
      IsClosedEmbedding (fun z : ↥Square ↦ Q z.val) ∧
      (∀ z ∈ Square, Injective (fderiv ℝ Q z)) ∧
      Q '' Square = P '' Square ∧
      (∀ t : ℝ, Q (t,0) = P (t,0)) ∧
      (∀ t ∈ J, Q (t,1) = upper t) ∧
      (∀ u : ℝ, Q (0,u) = P (0,u) ∧ Q (1,u) = P (1,u)) := by
  obtain ⟨V,k,hV,hJV,hk,hK,hMono,hk0,hk1,hkD,hqk,_⟩ :=
    exists_regular_closedPhaseInverse_of_contDiffAt hqC hqD hq0 hq1
  let A := longitudinalPhaseBlend k
  obtain ⟨hAE,hAR,hA0,hA1,hSides⟩ :=
    longitudinalPhaseBlend_closedSquare (hk.continuousOn.mono hJV) hMono hk0 hk1
  obtain ⟨hAC,hAD⟩ := longitudinalPhaseBlend_C2 hV hJV hk hkD
  have hAR' : A '' Square = Square := by
    exact (range_domRestrict (s := Square) (f := A)).symm.trans hAR
  have hMaps : MapsTo A Square Square := fun _ hz ↦ hAR' ▸ mem_image_of_mem A hz
  let S := V ×ˢ (univ : Set ℝ)
  let W := S ∩ A ⁻¹' U
  let Q := P ∘ A
  have hW : IsOpen W := hAC.continuousOn.isOpen_inter_preimage (hV.prod isOpen_univ) hU
  have hSW (z : ℝ × ℝ) (hz : z ∈ Square) : z ∈ W := ⟨⟨hJV hz.1,mem_univ _⟩,hSq (hMaps hz)⟩
  have hQC : ContDiffOn ℝ 2 Q W := hPC.comp (hAC.mono inter_subset_left) inter_subset_right
  let f (z : ↥Square) : ↥Square := ⟨A z.val,hMaps z.property⟩
  have hAcont : Continuous f := hAE.continuous.subtype_mk _
  have hAinj : Injective f := fun _ _ he ↦ hAE.injective (congrArg Subtype.val he)
  have hEmb : IsClosedEmbedding (fun z : ↥Square ↦ Q z.val) := by
    have : CompactSpace ↥Square := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
    exact hPE.comp (hAcont.isClosedEmbedding hAinj)
  refine ⟨Q,W,hW,hSW,hQC,hEmb,?_,?_,?_,?_,?_⟩
  · intro z hz
    have hO : IsOpen S := hV.prod isOpen_univ
    have hzS : z ∈ S := (hSW z hz).1
    have hPA : A z ∈ U := hSq (hMaps hz)
    have haD := ((hAC z hzS).contDiffAt (hO.mem_nhds hzS)).differentiableAt (by norm_num)
    have hpD := ((hPC (A z) hPA).contDiffAt (hU.mem_nhds hPA)).differentiableAt (by norm_num)
    have hQ := (hpD.hasFDerivAt.comp z haD.hasFDerivAt).fderiv
    change Injective (fderiv ℝ (P ∘ A) z)
    rw [hQ]
    exact (hPD (A z) (hMaps hz)).comp (hAD z hz)
  · change (P ∘ A) '' Square = P '' Square
    rw [Set.image_comp,hAR']
  · intro t
    change P (longitudinalPhaseBlend k (t,0)) = P (t,0)
    rw [hA0]
  · intro t ht
    change P (longitudinalPhaseBlend k (t,1)) = upper t
    rw [hA1,hUpper (k t) (hK ht),hqk t ht]
  · intro u
    exact ⟨congrArg P (hSides u).1,congrArg P (hSides u).2⟩

end LeanGeometry.Ilmanen1995
