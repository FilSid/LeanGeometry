module

public import LeanGeometry.Ilmanen1995.MaterialOldSlitClosedPortPairing
public import LeanGeometry.Ilmanen1995.MaterialCutOpenRefinementComposition
public import LeanGeometry.Ilmanen1995.RegularBallCanonicalRetainedBoundary
public import LeanGeometry.Ilmanen1995.MaterialClosedShoreOccurrenceReadout

/-! # Persistence of every unchanged lower visit at a real old-slit contact -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology

namespace MaterialFaceSlitFamily

local notation "I" => unitInterval
local notation "Plane" => ℝ × ℝ

variable {M ι J : Type*} [TopologicalSpace M] {U : Set M}
  (F : MaterialFaceSlitFamily U)
  {n : ι ⊕ F.Cut → ℕ}

local notation "E" => Σ i : ι ⊕ MaterialFaceSlitFamily.Cut F, Fin (n i)

/-- Every retained shore of an earlier depth is the identical labeled
shore of any later depth. -/
@[expose] public def retainedBoundaryShore_mono
    {d₀ d₁ : ConnectedComponents ↥U → ℕ} (hDepth : ∀ g, d₀ g ≤ d₁ g)
    (edge : J → E) (s : F.RetainedBoundaryShore d₀ edge) : F.RetainedBoundaryShore d₁ edge := by
  refine ⟨s.val,?_⟩
  obtain ⟨⟨a,i⟩,ha⟩ := s.property
  rw [← ha]
  cases a with
  | inl a => exact ⟨⟨Sum.inl a,i⟩,rfl⟩
  | inr a =>
    have ha' := a.property.trans_le (hDepth a.val.1)
    exact ⟨⟨Sum.inr ⟨a.val,ha'⟩,i⟩,rfl⟩

variable [LocallyConnectedSpace M] (f : ConnectedComponents ↥U)
  (d₀ d₁ : ConnectedComponents ↥U → ℕ)
  (α : ι → ℝ → M) {marks : Set M} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) marks n p)
  (edge : J → (Σ i : ι ⊕ F.Cut, Fin (n i)))
  (L : J → Icc (0 : ℝ) 1 → ↥(MaterialCutOpen.boundary (F.finalFace f)))
  (hRead : ∀ s t, (L s t).val.project.val = periodicGraphEdgePath (Sum.elim α F.path) p (edge s) t.val)
  (P₀ : MaterialCutOpen.RetainedBoundaryPresentation (F.prefixFace f (d₀ f)) (F.finalFace f)
    ((⋃ i, α i '' Icc (0 : ℝ) 1) ∪ F.prefixSlitCarrier d₀))
  (P₁ : MaterialCutOpen.RetainedBoundaryPresentation (F.prefixFace f (d₁ f)) (F.finalFace f)
    ((⋃ i, α i '' Icc (0 : ℝ) 1) ∪ F.prefixSlitCarrier d₁))

local notation "A" => MaterialFaceSlitFamily.prefixFace F f (d₀ f)
local notation "B" => MaterialFaceSlitFamily.prefixFace F f (d₁ f)
local notation "Fine" => MaterialFaceSlitFamily.finalFace F f
local notation "R₀" => MaterialFaceSlitFamily.retainedBoundaryShoreLift F f d₀ α data P₀ edge L hRead
local notation "R₁" => MaterialFaceSlitFamily.retainedBoundaryShoreLift F f d₁ α data P₁ edge L hRead
local notation "Port₀" => (MaterialFaceSlitFamily.RetainedBoundaryShore F d₀ edge × Bool)

include data in
/-- At a genuine minimizing splice into an older slit, any coarse visit
on the unchanged lower side retains precisely its original endpoint
pair in the successor. The old labels and endpoint flags are unchanged.
This applies individually even when earlier incident cuts create several
lower branches at the same material point. -/
public theorem exists_earlierSlit_lower_port_pairs_preserved
    (hU : IsOpen U)
    (hMin : PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))
    {j k : Fin (F.cuts f).length} (hjk : j < k)
    (hDepth : ∀ g, d₀ g ≤ d₁ g) (hOld : d₀ f = k.val) (hNew : d₁ f = k.val+1)
    {x y : ℂ} (hDir : (x,y) = (F.cuts f)[k.val] ∨ (y,x) = (F.cuts f)[k.val])
    (hx : x ∈ openSegment ℝ ((F.cuts f)[j.val]).1 ((F.cuts f)[j.val]).2)
    (hLocal₀ : ∀ z : ↥(closure Fine), ∃ κ : Type, Nonempty (MaterialCenteredBankFamily A z.val κ))
    (hLocal₁ : ∀ z : ↥(closure Fine), ∃ κ : Type, Nonempty (MaterialCenteredBankFamily B z.val κ))
    (hCanonical₀ : ∀ w, (P₀.map w).val = MaterialCutOpen.forgetCuts
      (F.finalFace_subset_prefixFace f (d₀ f)) hLocal₀ w.val.val)
    (hCanonical₁ : ∀ w, (P₁.map w).val = MaterialCutOpen.forgetCuts
      (F.finalFace_subset_prefixFace f (d₁ f)) hLocal₁ w.val.val) :
    ∃ (e : OpenPartialHomeomorph M Plane) (δ : ℝ), 0 < δ ∧ (F.chart f).symm x ∈ e.source ∧
      e ((F.chart f).symm x) = 0 ∧ e.target = slitTJunctionBox δ ∧
      let Lower := e.symm '' (Ioo (-δ) δ ×ˢ Ioo (-δ) 0)
      ∀ u v : Port₀, (materialShoreEndpointAt R₀ u).val.side.IsOn Lower →
        (materialShoreEndpointAt R₀ u = materialShoreEndpointAt R₀ v ↔
          materialShoreEndpointAt R₁ (F.retainedBoundaryShore_mono hDepth edge u.1,u.2) =
            materialShoreEndpointAt R₁ (F.retainedBoundaryShore_mono hDepth edge v.1,v.2)) := by
  obtain ⟨e,δ,hδ,hxS,hZero,hTarget,_,hGeom⟩ :=
    F.exists_material_earlier_slit_splice_chart hU f hMin hjk hDir hx
  refine ⟨e,δ,hδ,hxS,hZero,hTarget,?_⟩
  intro Lower u v hOn
  have hAB : B ⊆ A := F.prefixFace_mono f (hDepth f)
  have hBC : Fine ⊆ B := F.finalFace_subset_prefixFace f (d₁ f)
  have hC : IsOpen (connectedComponentIn U (F.representative f).val) := hU.connectedComponentIn
  have hClosure : closure B = closure Fine :=
    (F.closure_prefixFace f (d₁ f) hC).trans (F.closure_finalFace f hC).symm
  have hLocal₁₀ (z : ↥(closure B)) :
      ∃ κ : Type, Nonempty (MaterialCenteredBankFamily A z.val κ) :=
    hLocal₀ ⟨z.val,hClosure ▸ z.property⟩
  let q := MaterialCutOpen.forgetCuts hAB hLocal₁₀
  have hLowerEq : Lower ∩ A ⊆ B := by
    rintro _ ⟨⟨w,hw,rfl⟩,hA⟩
    have hwT : w ∈ e.target := hTarget ▸ ⟨hw.1,hw.2.1,hw.2.2.trans hδ⟩
    have hwS := e.map_target hwT
    have hwLo : (e (e.symm w)).2 ≤ 0 := by
      rw [e.right_inv hwT]
      exact hw.2.2.le
    have hB := (hGeom _ hwS).2.2.1 hwLo
    rw [hOld] at hA
    rw [hNew,F.prefixFace_succ_eq_sdiff f k]
    exact hB.mpr hA
  have hRead₁₀ (w : Port₀) :
      q (materialShoreEndpointAt R₁ (F.retainedBoundaryShore_mono hDepth edge w.1,w.2)).val =
        (materialShoreEndpointAt R₀ w).val := by
    let t : I := if w.2 then 1 else 0
    have h₁ := hCanonical₁ (F.retainedBoundaryFineShore f d₁ α data edge L hRead
      (F.retainedBoundaryShore_mono hDepth edge w.1) t)
    have h₀ := hCanonical₀ (F.retainedBoundaryFineShore f d₀ α data edge L hRead w.1 t)
    change q (R₁ (F.retainedBoundaryShore_mono hDepth edge w.1) t).val = (R₀ w.1 t).val
    exact (congrArg q h₁).trans
      ((MaterialCutOpen.forgetCuts_comp_apply hAB hBC hLocal₁₀ hLocal₁ hLocal₀
        (L w.1.val t).val).trans h₀.symm)
  let a := materialShoreEndpointAt R₁ (F.retainedBoundaryShore_mono hDepth edge u.1,u.2)
  let b := materialShoreEndpointAt R₁ (F.retainedBoundaryShore_mono hDepth edge v.1,v.2)
  have hOn' : (q a.val).side.IsOn Lower := (hRead₁₀ u).symm ▸ hOn
  have hIff := MaterialCutOpen.forgetCuts_eq_iff_of_coarse_on_unchanged_set hAB hLocal₁₀ a.val b.val
    hOn' hLowerEq
  constructor
  · intro h
    apply Subtype.ext
    apply hIff.mp
    exact (hRead₁₀ u).trans ((congrArg Subtype.val h).trans (hRead₁₀ v).symm)
  · intro h
    apply Subtype.ext
    exact (hRead₁₀ u).symm.trans ((congrArg (fun z : ↥(MaterialCutOpen.boundary B) ↦ q z.val) h).trans (hRead₁₀ v))

end MaterialFaceSlitFamily

end LeanGeometry.Ilmanen1995
