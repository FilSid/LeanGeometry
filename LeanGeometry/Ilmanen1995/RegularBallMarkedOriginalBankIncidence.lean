module

public import LeanGeometry.Ilmanen1995.RegularBallFinalOriginalEdgePatches
public import LeanGeometry.Ilmanen1995.MaterialSideGermGraphRayLabels
import Mathlib.Tactic.Linarith

/-! # Actual material trace rays at a smooth marked original edge -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Filter Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "I" => Icc (0 : ℝ) 1

private def markedTrace (a : Option Bool) (t : ℝ) : Plane :=
  match a with
  | none => (t,0)
  | some false => (0,-t)
  | some true => (0,t)

private theorem markedTrace_box {d : ℝ} (a : Option Bool) {t : ℝ} (ht : t ∈ Icc 0 d) :
    markedTrace a t ∈ Icc (-d) d ×ˢ Icc (-d) d := by
  have h0 : (0 : ℝ) ∈ Icc (-d) d := ⟨neg_nonpos.mpr (ht.1.trans ht.2),ht.1.trans ht.2⟩
  have h₁ : t ∈ Icc (-d) d := ⟨h0.1.trans ht.1,ht.2⟩
  have h₂ : -t ∈ Icc (-d) d := ⟨neg_le_neg ht.2,(neg_nonpos.mpr ht.1).trans h0.2⟩
  cases a with
  | none => exact ⟨h₁,h0⟩
  | some b => cases b
              · exact ⟨h0,h₂⟩
              · exact ⟨h0,h₁⟩

private theorem continuous_markedTrace (a : Option Bool) : Continuous (markedTrace a) := by
  cases a with
  | none => exact continuous_id.prodMk continuous_const
  | some b => cases b
              · exact continuous_const.prodMk continuous_neg
              · exact continuous_const.prodMk continuous_id

private theorem markedTrace_bank (e : OpenPartialHomeomorph Plane Plane)
    (s : Bool) (t : ℝ) :
    e.symm (markedTrace (some s) t) = slitHalfEdgePatch e s (0,t) := by
  cases s <;> rfl

private theorem markedTrace_slit (e : OpenPartialHomeomorph Plane Plane) (s : Bool) (t : ℝ) :
    e.symm (markedTrace none t) = slitHalfEdgePatch e s (t,0) := by
  cases s <;> simp [slitHalfEdgePatch,markedTrace]

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

/-- At a minimizing slit attachment on a smooth original edge, the two
actual closed patches have a common slit ray and each has its own
original graph ray. The three punctured material rays select different
outgoing endpoint labels of the actual common subdivision. The label
for the other original face, if present, is not part of this assertion. -/
public theorem exists_marked_original_bank_endpoint_incidence_with_window
    (hr : 0 ≤ r) (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily U) [Finite (ConnectedComponents ↥U)]
    (f : ConnectedComponents ↥U) (j : ℕ) (hChart : F.chart f = materialComplexChart (S.charts j))
    (hMin : PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))
    (k : Fin (F.cuts f).length) {z w : ℂ}
    (hDir : (z,w) = (F.cuts f)[k.val] ∨ (w,z) = (F.cuts f)[k.val])
    (hGraph : (F.chart f).symm z ∈ D.graph)
    {ι : Type*} [Finite ι] {α : ι → ℝ → M} {V : Set M} {n : ι ⊕ F.Cut → ℕ}
    {p : ∀ i, Fin (n i+1) → ℝ} (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
    (hCover : (⋃ d : Σ i, Fin (n i), periodicGraphClosedEdge (Sum.elim α F.path) p d) =
      D.graph ∪ ⋃ d : F.Cut, F.path d '' I)
    (hMark : (F.chart f).symm z ∈ V) :
    ∃ (e : OpenPartialHomeomorph Plane Plane) (δ : ℝ), 0 < δ ∧
      let a := S.charts j
      let x := (F.chart f).symm z
      let Q := Icc 0 δ ×ˢ Icc 0 δ
      let B (s : Bool) := a.symm '' (slitHalfEdgePatch e s '' Q)
      let g := fun (s : Option Bool) (t : ℝ) ↦ a.symm (e.symm (match s with
        | none => (t,0)
        | some false => (0,-t)
        | some true => (0,t)))
      let Γ := Sum.elim α F.path
      let W := e.symm '' (Ioo (-δ) δ ×ˢ Ioo (-δ) δ)
      let O (s : Bool) := slitHalfEdgePatch e s '' (Ioo 0 δ ×ˢ Ioo 0 δ)
      e.symm 0 = Complex.equivRealProdCLM z ∧
      Icc (-δ) δ ×ˢ Icc (-δ) δ ⊆ e.target ∧ IsOpen W ∧ W ⊆ a.target ∧
      (∀ s, IsOpen (O s) ∧ IsConnected (O s) ∧
        closure (O s) = slitHalfEdgePatch e s '' Q ∧ slitHalfEdgePatch e s '' Q ⊆ a.target) ∧
      Disjoint (O true) (O false) ∧
      W ∩ (a '' (connectedComponentIn U (F.representative f).val \
        ⋃ d : Fin (F.cuts f).length, F.path ⟨f,d⟩ '' I)) = O true ∪ O false ∧
      (∀ s, g s 0 = x ∧ ContinuousOn (g s) (Icc 0 δ)) ∧
      (∀ s, g (some s) '' Icc 0 δ ⊆ D.graph ∩ B s) ∧
      (∀ s, g none '' Icc 0 δ ⊆ (F.path ⟨f,k⟩ '' I) ∩ B s) ∧
      B true ∩ B false = g none '' Icc 0 δ ∧
      ∃ ports : Option Bool ↪ {d : (Σ i, Fin (n i)) × Bool // periodicEdgeEndpoint Γ p d = x},
        ∀ s, ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧
          MapsTo (g s) (Ioo 0 ε) (periodicGraphOpenEdge Γ p (ports s).val.1) := by
  classical
  let a := S.charts j
  let x := (F.chart f).symm z
  let Γ := Sum.elim α F.path
  let G := ⋃ d : Σ i, Fin (n i), periodicGraphClosedEdge Γ p d
  obtain ⟨e,δ,hδ,_,hWo,hWT,hBanks,hDis,_,hPhys,hUnion,_,_,hTrace,_,hOld,_,hCenter,hBox⟩ :=
    D.exists_C2_final_original_edge_slit_patches_with_box hr hC2 F f j hChart hMin k hDir hGraph
  let Q := Icc 0 δ ×ˢ Icc 0 δ
  let B (s : Bool) := a.symm '' (slitHalfEdgePatch e s '' Q)
  let g (s : Option Bool) (t : ℝ) := a.symm (e.symm (markedTrace s t))
  have hAt : a.symm (Complex.equivRealProdCLM z) = x := by
    change _ = (F.chart f).symm z
    rw [hChart]
    rfl
  have h0 (s : Option Bool) : g s 0 = x := by
    have hP : markedTrace s 0 = (0 : Plane) := by
      cases s with
      | none => rfl
      | some b => cases b <;> simp [markedTrace]
    exact (congrArg (a.symm ∘ e.symm) hP).trans ((congrArg a.symm hCenter).trans hAt)
  have hE (s : Option Bool) : MapsTo (markedTrace s) (Icc 0 δ) e.target :=
    fun _ ht ↦ hBox (markedTrace_box s ht)
  have hA (s : Option Bool) : MapsTo (e.symm ∘ markedTrace s) (Icc 0 δ) a.target := by
    intro t ht
    cases s with
    | none =>
      obtain ⟨_,_,_,_,_,_,hB,_⟩ := hBanks true
      exact hB ⟨(t,0),⟨ht,le_rfl,hδ.le⟩,(markedTrace_slit e true t).symm⟩
    | some s =>
      obtain ⟨_,_,_,_,_,_,hB,_⟩ := hBanks s
      exact hB ⟨(0,t),⟨⟨le_rfl,hδ.le⟩,ht⟩,(markedTrace_bank e s t).symm⟩
  have hC (s : Option Bool) : ContinuousOn (g s) (Icc 0 δ) :=
    a.continuousOn_symm.comp (e.continuousOn_symm.comp (continuous_markedTrace s).continuousOn (hE s)) (hA s)
  have hOldB (s : Bool) : g (some s) '' Icc 0 δ ⊆ D.graph ∩ B s := by
    rintro _ ⟨t,ht,rfl⟩
    rw [show g (some s) t = a.symm (slitHalfEdgePatch e s (0,t)) from congrArg a.symm (markedTrace_bank e s t)]
    exact ⟨hOld s t ht,⟨_,⟨(0,t),⟨⟨le_rfl,hδ.le⟩,ht⟩,rfl⟩,rfl⟩⟩
  have hCommon : a.symm '' (e.symm '' (Icc 0 δ ×ˢ ({0} : Set ℝ))) = g none '' Icc 0 δ := by
    rw [image_image]
    ext v
    constructor
    · rintro ⟨⟨t,u⟩,⟨ht,hu⟩,rfl⟩
      change u = 0 at hu
      subst u
      exact ⟨t,ht,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨(t,0),⟨ht,rfl⟩,rfl⟩
  have hSlitB (s : Bool) : g none '' Icc 0 δ ⊆ (F.path ⟨f,k⟩ '' I) ∩ B s := by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨hTrace (hCommon.symm ▸ mem_image_of_mem (g none) ht),?_⟩
    exact ⟨_,⟨(t,0),⟨ht,le_rfl,hδ.le⟩,(markedTrace_slit e s t).symm⟩,rfl⟩
  have hInto (s : Option Bool) : MapsTo (g s) (Ioo 0 δ) G := by
    intro t ht
    change g s t ∈ (⋃ d : Σ i, Fin (n i), periodicGraphClosedEdge (Sum.elim α F.path) p d)
    rw [hCover]
    cases s with
    | none => exact Or.inr (mem_iUnion.mpr ⟨⟨f,k⟩,(hSlitB true (mem_image_of_mem _ (Ioo_subset_Icc_self ht))).1⟩)
    | some s => exact Or.inl (hOldB s (mem_image_of_mem _ (Ioo_subset_Icc_self ht))).1
  have hxV : x ∈ periodicGraphVertices Γ p := by
    by_contra h
    have hxFull : x ∈ G := by
      change x ∈ (⋃ d : Σ i, Fin (n i), periodicGraphClosedEdge (Sum.elim α F.path) p d)
      rw [hCover]
      exact Or.inl hGraph
    obtain ⟨d,hd,_⟩ := data.existsUnique_openEdge_of_mem_graph_not_vertex hxFull h
    exact disjoint_left.mp (data.avoids_marks d) hd hMark
  have hCoords {s q : Option Bool} {u v : ℝ} (hu : u ∈ Icc 0 δ) (hv : v ∈ Icc 0 δ)
      (he : g s u = g q v) : markedTrace s u = markedTrace q v :=
    e.symm.injOn (hE s hu) (hE q hv) (a.symm.injOn (hA s hu) (hA q hv) he)
  have hSide {s q : Option Bool} {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
      (h : markedTrace s u = markedTrace q v) : s = q := by
    have hX := congrArg Prod.fst h
    have hY := congrArg Prod.snd h
    rcases s with _ | (_ | _) <;> rcases q with _ | (_ | _) <;>
      simp [markedTrace] at hX hY ⊢ <;> linarith
  have hNonzero (s : Option Bool) (t : ℝ) (ht : t ∈ Ioo 0 δ) : g s t ≠ g s 0 := by
    intro he
    have hc := hCoords (Ioo_subset_Icc_self ht) ⟨le_rfl,hδ.le⟩ he
    have hX := congrArg Prod.fst hc
    have hY := congrArg Prod.snd hc
    rcases s with _ | (_ | _) <;> simp [markedTrace] at hX hY <;> linarith [ht.1]
  have hSelect (s : Option Bool) :
      ∃ d : {d : (Σ i, Fin (n i)) × Bool // periodicEdgeEndpoint Γ p d = x},
        ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ MapsTo (g s) (Ioo 0 ε) (periodicGraphOpenEdge Γ p d.val.1) := by
    obtain ⟨d,⟨hd,ε,hε,hεδ,hMap⟩,_⟩ := data.existsUnique_endpoint_on_material_ray hδ (hC s)
      ((h0 s).symm ▸ hxV) (hInto s) (fun t ht ↦ hNonzero s t ht)
    exact ⟨⟨d,hd.trans (h0 s)⟩,ε,hε,hεδ,hMap⟩
  choose ports ε hε hεδ hMap using hSelect
  have hPorts : Injective ports := by
    intro s q he
    obtain ⟨η,hη,hη1,hS⟩ := data.exists_directedTail_subset_materialRay (ports s).val
      (hε s) ((hC s).mono (Icc_subset_Icc le_rfl (hεδ s))) ((h0 s).trans (ports s).property.symm) (hMap s)
    obtain ⟨θ,hθ,_,hQ⟩ := data.exists_directedTail_subset_materialRay (ports q).val
      (hε q) ((hC q).mono (Icc_subset_Icc le_rfl (hεδ q))) ((h0 q).trans (ports q).property.symm) (hMap q)
    have hmin : 0 < min η θ := lt_min hη hθ
    let t : I := ⟨min η θ/2,(half_pos hmin).le,(half_lt_self hmin).le.trans ((min_le_left _ _).trans hη1)⟩
    obtain ⟨u,hu,hU⟩ := hS t ⟨half_pos hmin,(half_lt_self hmin).trans_le (min_le_left _ _)⟩
    obtain ⟨v,hv,hV⟩ := hQ t ⟨half_pos hmin,(half_lt_self hmin).trans_le (min_le_right _ _)⟩
    exact hSide hu.1 hv.1 (hCoords ⟨hu.1.le,hu.2.le.trans (hεδ s)⟩
      ⟨hv.1.le,hv.2.le.trans (hεδ q)⟩ (hU.trans (he.symm ▸ hV.symm)))
  have hBasic (s : Bool) :
      IsOpen (slitHalfEdgePatch e s '' (Ioo 0 δ ×ˢ Ioo 0 δ)) ∧
      IsConnected (slitHalfEdgePatch e s '' (Ioo 0 δ ×ˢ Ioo 0 δ)) ∧
      closure (slitHalfEdgePatch e s '' (Ioo 0 δ ×ˢ Ioo 0 δ)) = slitHalfEdgePatch e s '' Q ∧
      slitHalfEdgePatch e s '' Q ⊆ a.target := by
    obtain ⟨hO,hConn,_,_,_,hClosure,hTarget,_⟩ := hBanks s
    exact ⟨hO,hConn,hClosure,hTarget⟩
  exact ⟨e,δ,hδ,hCenter,hBox,hWo,hWT,hBasic,hDis,hUnion,fun s ↦ ⟨h0 s,hC s⟩,hOldB,hSlitB,hPhys.trans hCommon,
    ⟨ports,hPorts⟩,fun s ↦ ⟨ε s,hε s,hεδ s,hMap s⟩⟩

/-- The actual endpoint labels of both original graph rays and the
common slit ray at a marked attachment. -/
public theorem exists_marked_original_bank_endpoint_incidence
    (hr : 0 ≤ r) (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily U) [Finite (ConnectedComponents ↥U)]
    (f : ConnectedComponents ↥U) (j : ℕ) (hChart : F.chart f = materialComplexChart (S.charts j))
    (hMin : PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))
    (k : Fin (F.cuts f).length) {z w : ℂ}
    (hDir : (z,w) = (F.cuts f)[k.val] ∨ (w,z) = (F.cuts f)[k.val])
    (hGraph : (F.chart f).symm z ∈ D.graph)
    {ι : Type*} [Finite ι] {α : ι → ℝ → M} {V : Set M} {n : ι ⊕ F.Cut → ℕ}
    {p : ∀ i, Fin (n i+1) → ℝ} (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
    (hCover : (⋃ d : Σ i, Fin (n i), periodicGraphClosedEdge (Sum.elim α F.path) p d) =
      D.graph ∪ ⋃ d : F.Cut, F.path d '' I)
    (hMark : (F.chart f).symm z ∈ V) :
    ∃ (e : OpenPartialHomeomorph Plane Plane) (δ : ℝ), 0 < δ ∧
      let a := S.charts j
      let x := (F.chart f).symm z
      let Q := Icc 0 δ ×ˢ Icc 0 δ
      let B (s : Bool) := a.symm '' (slitHalfEdgePatch e s '' Q)
      let g := fun (s : Option Bool) (t : ℝ) ↦ a.symm (e.symm (match s with
        | none => (t,0)
        | some false => (0,-t)
        | some true => (0,t)))
      let Γ := Sum.elim α F.path
      (∀ s, g s 0 = x ∧ ContinuousOn (g s) (Icc 0 δ)) ∧
      (∀ s, g (some s) '' Icc 0 δ ⊆ D.graph ∩ B s) ∧
      (∀ s, g none '' Icc 0 δ ⊆ (F.path ⟨f,k⟩ '' I) ∩ B s) ∧
      B true ∩ B false = g none '' Icc 0 δ ∧
      ∃ ports : Option Bool ↪ {d : (Σ i, Fin (n i)) × Bool // periodicEdgeEndpoint Γ p d = x},
        ∀ s, ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧
          MapsTo (g s) (Ioo 0 ε) (periodicGraphOpenEdge Γ p (ports s).val.1) := by
  obtain ⟨e,δ,hδ,_,_,_,_,_,_,_,hRay,hOld,hSlit,hMeet,hPorts⟩ :=
    D.exists_marked_original_bank_endpoint_incidence_with_window hr hC2 F f j hChart hMin k
      hDir hGraph data hCover hMark
  exact ⟨e,δ,hδ,hRay,hOld,hSlit,hMeet,hPorts⟩

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
