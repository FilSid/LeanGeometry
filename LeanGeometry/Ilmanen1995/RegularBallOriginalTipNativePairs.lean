module

public import LeanGeometry.Ilmanen1995.RegularBallOriginalSpliceEndpointPairs
public import LeanGeometry.Ilmanen1995.RegularBallPrefixOriginalSplitFiber
public import LeanGeometry.Ilmanen1995.MaterialPrefixStepShoreLabels
public import LeanGeometry.Ilmanen1995.MaterialOriginalEdgeSubdivisionSides

/-! # Deterministic cut-child and sign readout of the original tip pairs -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open AffineMap Function Set Topology
open scoped ContDiff

local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1
local notation "Plane" => ℝ × ℝ

private theorem mapped_shore_eq_of_edge_sign {M J : Type*} [TopologicalSpace M]
    {W : Set M} {F : MaterialFaceSlitFamily W} {f : ConnectedComponents ↥W}
    {α : J → ℝ → M} {n : J ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
    {u v : F.RefinedBoundaryOpenShore α p f} (he : u.1 = v.1) (hs : u.2.val = v.2.val) :
    u = v := by
  rcases u with ⟨a,s⟩
  rcases v with ⟨b,t⟩
  change a = b at he
  subst b
  exact congrArg (Sigma.mk a) (Subtype.ext hs)

variable {M E J : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Finite J]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ} (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

variable (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
  (j : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph) → ℕ)
  (hCharts : ∀ f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph),
    F.chart f = materialComplexChart (S.charts (j f)))
  (hMin : ∀ f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph),
    PlanarCrosscutChainMinimizing (F.chart f '' connectedComponentIn
      (S.position ⁻¹' Metric.ball y r \ D.graph) (F.representative f).val) (F.cuts f))
  (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))
  (α : J → ℝ → M) {n : J ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path)
    (materialIntervalEndpointSet (Sum.elim α F.path)) n p)

local notation "Γ" => Sum.elim α F.path
local notation "Edge" => Σ i : J ⊕ F.Cut, Fin (n i)
local notation "Shore" => F.RefinedBoundaryOpenShore α p f
local notation "B" => F.finalFace f

set_option quotPrecheck false in
local notation "Bdry" X => ↥(MaterialCutOpen.boundary X)
set_option quotPrecheck false in
local notation "Ret[" d "]" => F.RetainedBoundaryShore (fun _ ↦ d) (fun s : Shore ↦ s.1)
local notation "G" k => max (⋃ i, α i '' I) (F.prefixSlitCarrier (fun _ ↦ k))

include j hCharts hMin data in
set_option maxHeartbeats 800000 in
/-- At an original-graph tip of the actual next slit, the two old ports
can be indexed by the native signed new shores. Their coarse lifted
point is the unique old boundary visit over the actual slit tip.
After insertion each old port joins precisely the given sign of the
first or last normalized child at that tip. -/
public theorem exists_native_original_tip_ports
    (hr : 0 ≤ r) (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (hOld : (⋃ i, α i '' I) = D.graph)
    (C : ∀ e : Edge, MaterialOpenEdgeLiftCatalog B
      (fun t : I° ↦ periodicGraphEdgePath Γ p e t.val) (F.RefinedOpenShoreLabel α p f e))
    (L : Shore → I → Bdry B) (hL : ∀ s, Continuous (L s))
    (hLRead : ∀ s t, (L s t).val.project.val = periodicGraphEdgePath Γ p s.1 t.val)
    (hNative : ∀ s (t : I°), (L s (MaterialCutOpen.openUnitParam t)).val = (C s.1).lift s.2 t)
    (k : Fin (F.cuts f).length)
    (P₀ : MaterialCutOpen.RetainedBoundaryPresentation (F.prefixFace f k.val) B (G k.val))
    (P₁ : MaterialCutOpen.RetainedBoundaryPresentation (F.prefixFace f (k.val+1)) B (G (k.val+1)))
    (b : Bool) (hGraph : F.path ⟨f,k⟩ (if b then 1 else 0) ∈ D.graph) :
    let x := F.path ⟨f,k⟩ (if b then 1 else 0)
    let R₀ := F.retainedBoundaryShoreLift f (fun _ ↦ k.val) α data P₀ (fun s : Shore ↦ s.1) L hLRead
    let R₁ := F.retainedBoundaryShoreLift f (fun _ ↦ k.val+1) α data P₁ (fun s : Shore ↦ s.1) L hLRead
    let cell := materialSubdivisionCellIndex b ⟨0,(data.ordered (Sum.inr ⟨f,k⟩)).1⟩
    ∃ (old : Bool → Ret[k.val] × Bool) (coarse : Bdry (F.prefixFace f k.val)),
      Injective old ∧ coarse.val.project.val = x ∧
      (∀ s, materialShoreEndpointAt R₀ (old s) = coarse) ∧
      (∀ u : Ret[k.val] × Bool, (materialShoreEndpointAt R₀ u).val.project.val = x ↔
        ∃ s : Bool, u = old s) ∧
      ∀ s : Bool, materialShoreEndpointAt R₁
        (F.retainedBoundaryShoreStepEmbedding f α p k.val (old s).1,(old s).2) =
        materialShoreEndpointAt R₁ (F.newSlitRetainedBoundaryShore f α p k s cell,b) := by
  intro x R₀ R₁ cell
  let d : J ⊕ F.Cut := Sum.inr ⟨f,k⟩
  let a := ((F.cuts f)[k.val]).1
  let c := ((F.cuts f)[k.val]).2
  let z := if b then c else a
  let w := if b then a else c
  have hz : (F.chart f).symm z = x := by
    cases b
    · change (F.chart f).symm a = (F.chart f).symm (lineMap a c 0)
      rw [lineMap_apply_zero]
    · change (F.chart f).symm c = (F.chart f).symm (lineMap a c 1)
      rw [lineMap_apply_one]
  have hDir : (z,w) = (F.cuts f)[k.val] ∨ (w,z) = (F.cuts f)[k.val] := by
    cases b
    · exact Or.inl (Prod.eta _)
    · exact Or.inr (Prod.eta _)
  have hMarked : x ∈ materialIntervalEndpointSet Γ := by
    cases b
    · exact Or.inl ⟨d,rfl⟩
    · exact Or.inr ⟨d,rfl⟩
  have hCover : (⋃ d : Edge, periodicGraphClosedEdge Γ p d) =
      D.graph ∪ ⋃ d : F.Cut, F.path d '' I := by
    calc
      _ = ⋃ (i : J ⊕ F.Cut), ⋃ k : Fin (n i), periodicGraphClosedEdge Γ p ⟨i,k⟩ := iUnion_sigma ..
      _ = ⋃ (i : J ⊕ F.Cut), Γ i '' I := iUnion_congr fun i ↦ (data.cover i).symm
      _ = _ := by rw [iUnion_sum]; exact congrArg (· ∪ ⋃ d : F.Cut, F.path d '' I) hOld
  obtain ⟨pre,post,sign,m,b',hInj,hReadOld,_,hSign,hPhysical,hFlag,hPre,hPreAll,hPost⟩ :=
    D.exists_original_splice_normalized_endpoint_pairs F j hCharts hMin f α data hr hC2
      hOld hCover C L hL hLRead hNative (fun _ ↦ k.val) (fun _ ↦ k.val+1) P₀ P₁ k
      rfl rfl hDir (hz.symm ▸ hGraph) (hz.symm ▸ hMarked)
  have hac : a ≠ c := by
    intro he
    have hX : F.path ⟨f,k⟩ 0 = F.path ⟨f,k⟩ 1 := by
      change (F.chart f).symm (lineMap a c 0) = (F.chart f).symm (lineMap a c 1)
      rw [lineMap_apply_zero,lineMap_apply_one,he]
    have h01 : (0 : I) = 1 := (F.embedding f k).injective hX
    exact zero_ne_one (congrArg (fun t : I ↦ t.val) h01)
  have hb : b' = b := by
    rcases hFlag with h | h
    · cases b
      · exact h.2.1
      · exact (hac (congrArg Prod.fst h.1).symm).elim
    · cases b
      · exact (hac ((congrArg Prod.fst h.1).symm)).elim
      · exact h.2.1
  have hm : m = cell := by
    change m = materialSubdivisionCellIndex b ⟨0,(data.ordered d).1⟩
    apply Fin.ext
    rcases hFlag with h | h
    · have hb0 : b = false := hb.symm.trans h.2.1
      rw [hb0]
      exact h.2.2
    · have hb1 : b = true := hb.symm.trans h.2.1
      rw [hb1]
      simp only [materialSubdivisionCellIndex,ite_true,Fin.revPerm_apply,Fin.val_rev]
      omega
  obtain ⟨coarse,_,hCoarse,hUnique,_⟩ :=
    D.exists_prefixOriginal_split_boundary_fiber hr hC2 F f (j f) (hCharts f) (hMin f)
      k hDir (hz.symm ▸ hGraph)
  have hOldPost (t : Bool) :
      (post (t,false)).val = (F.retainedBoundaryShoreStepEmbedding f α p k.val (pre t).1,(pre t).2) := by
    have he := hReadOld t
    exact Prod.ext (Subtype.ext (congrArg (fun a : Shore × Bool ↦ a.1) he.symm))
      (congrArg (fun a : Shore × Bool ↦ a.2) he.symm)
  have hNewPost (s : Bool) :
      (post (sign.symm s,true)).val = (F.newSlitRetainedBoundaryShore f α p k s cell,b) := by
    have he := hPhysical (sign.symm s)
    refine Prod.ext (Subtype.ext (mapped_shore_eq_of_edge_sign ?_ ?_))
      ((congrArg (fun a : Edge × Bool ↦ a.2) he).trans hb)
    · exact (congrArg (fun a : Edge × Bool ↦ a.1) he).trans
        (congrArg (fun i : Fin (n d) ↦ (⟨d,i⟩ : Edge)) hm)
    · rw [hSign,sign.apply_symm_apply]
      exact (congrArg (fun v : Shore ↦ v.2.val) (F.newSlitRetainedBoundaryShore_val f α p k s cell)).symm
  let old (s : Bool) := pre (sign.symm s)
  have hOldProj (t : Bool) : (materialShoreEndpointAt R₀ (pre t)).val.project.val = x := by
    let s := (pre t).1
    let u : I := if (pre t).2 then 1 else 0
    let r := F.retainedBoundaryShoreStepEmbedding f α p k.val s
    have hEq : (R₀ s u).val.project.val = (R₁ r u).val.project.val :=
      (P₀.project_map (F.retainedBoundaryFineShore f (fun _ ↦ k.val) α data
        (fun s : Shore ↦ s.1) L hLRead s u)).trans
      (P₁.project_map (F.retainedBoundaryFineShore f (fun _ ↦ k.val+1) α data
        (fun s : Shore ↦ s.1) L hLRead r u)).symm
    have ht := (post (t,false)).property
    rw [hOldPost t] at ht
    exact hEq.trans (ht.trans hz)
  refine ⟨old,coarse,hInj.comp sign.symm.injective,hCoarse.trans hz,
    fun s ↦ hUnique _ ((hOldProj (sign.symm s)).trans hz.symm),?_,?_⟩
  · intro u
    constructor
    · intro h
      have hV := hUnique _ (h.trans hz.symm)
      have hF := hUnique _ ((hOldProj false).trans hz.symm)
      obtain ⟨t,ht⟩ := (hPreAll u).mp (hV.trans hF.symm)
      exact ⟨sign t,by simpa only [old,sign.symm_apply_apply] using ht⟩
    · rintro ⟨t,rfl⟩
      exact hOldProj (sign.symm t)
  · intro s
    have he := (hPost (sign.symm s) (sign.symm s) false true).mpr rfl
    rw [hOldPost,hNewPost] at he
    exact he

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
