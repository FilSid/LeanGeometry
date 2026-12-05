module

public import LeanGeometry.Ilmanen1995.NativeMarkedMaterialPanelLift
public import LeanGeometry.Ilmanen1995.NativeSubchordTriangles
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Smooth and cut-open triangles of the same marked native subchord -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open AffineMap Function Set Topology Schoenflies
open scoped ContDiff unitInterval

local notation "S¹" => AddCircle (1 : ℝ)
local notation "Plane" => ℝ × ℝ
local notation "Q" => Schoenflies.Plane
local notation "Δ" => standardCoordinateTriangle
local notation "J" => Icc (0 : ℝ) 1

/-- The actual marked polygonal subchord and the corresponding stored
boundary subphase bound two regular physical triangles. The same two
triangles lift to the original material strip, with exact closed edge
and shared-diagonal readouts. -/
public theorem NativeRefinedChordTrackData.exists_smoothLifted_markedSubchord_twoTriangles
    {M : Type*} [TopologicalSpace M] [T2Space M] {U : Set M}
    {F : MaterialFaceSlitFamily U} {f : ConnectedComponents ↥U}
    {phase : S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f))}
    {n k m : ℕ} {γ : Fin n → ℝ → ℂ}
    (data : NativeRefinedChordTrackData phase γ k m)
    (hk : 2 ≤ k)
    (hRead : ∀ (i : Fin n) (t : I), γ i t.val =
      F.chart f (phase (materialVisitPhase i t.val)).val.project.val)
    {K : Geometry.SimplicialComplex ℝ Q} (i : Fin n) (j : Fin k)
    (marks : @NativeChordMarkData n k m data.a data.η data.δ data.R data.h data.e
      data.mesh data.size data.P K i j)
    {u₀ u₁ : ℝ} (h₀ : u₀ ∈ J) (h₁ : u₁ ∈ J) (hOrder : u₀ < u₁) :
    let Z : Set Plane := {z | ∃ t ∈ Icc u₀ u₁, z.1 = marks.q t ∧ z.2 ∈ Icc 0 (marks.depth t)}
    let s := data.η*(data.a-data.h)
    let c := lineMap (data.P i ((j.val : ℝ)/(k : ℝ),s))
      (data.P i (((j.val : ℝ)+1)/(k : ℝ),s))
    InjOn (data.P i) Z →
    ∃ C : Plane → Plane,
      let d₀ := data.P i ∘ C
      let d₁ := d₀ ∘ radialWedgeFlip
      let d : Fin 2 → Plane → ℂ := ![d₀,d₁]
      (∀ v, ∃ V : Set Plane, IsOpen V ∧ Δ ⊆ V ∧ ContDiffOn ℝ 2 (d v) V ∧
        IsClosedEmbedding (fun z : Δ ↦ d v z.val) ∧
        ∀ z ∈ Δ, Injective (fderiv ℝ (d v) z)) ∧
      (d₀ '' Δ ∪ d₁ '' Δ = (data.P i) '' Z) ∧
      (d₀ '' Δ ∩ d₁ '' Δ = (fun t : ℝ ↦ d₀ (t,1-t)) '' J) ∧
      (∀ t : ℝ, d₀ (1-t,t) = d₁ (t,1-t)) ∧
      (∀ t ∈ J, d₀ (t,0) = lineMap (c u₀) (c u₁) t ∧
        d₁ (t,0) = data.P i (lineMap (marks.q u₀) (marks.q u₁) (1-t),0)) ∧
      (∀ t : ℝ, d₀ (0,t) = data.P i (marks.q u₀,(1-t)*marks.depth u₀) ∧
        d₁ (0,t) = data.P i (marks.q u₁,t*marks.depth u₁)) ∧
      ∃ L : Fin 2 → Δ → MaterialCutOpen (F.finalFace f),
        (∀ v, IsClosedEmbedding (L v)) ∧
        (⋃ v, range (L v)) = materialAnnulusOver data.annulus
          (materialVisitPhase i '' Icc (marks.q u₀) (marks.q u₁)) ∧
        (∀ v z, F.chart f (L v z).project.val = d v z.val) ∧
        (∀ v w z y, L v z = L w y ↔ d v z.val = d w y.val) ∧
        ∀ v z t, t ∈ Icc u₀ u₁ → ∀ u : I,
          d v z.val = data.P i (marks.q t,u.val*marks.depth t) ↔
            L v z = data.annulus (materialVisitPhase i (marks.q t),u) := by
  intro Z s c hI
  let W := Ioo (-data.δ) (1+data.δ) ×ˢ Ioo (-data.δ) data.δ
  have hW : IsOpen W := isOpen_Ioo.prod isOpen_Ioo
  have hJ : Icc u₀ u₁ ⊆ J := Icc_subset_Icc h₀.1 h₁.2
  have hkR : (0 : ℝ) < k := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hRegion : Z ⊆ W := by
    rintro ⟨x,y⟩ ⟨t,ht,hx,hy⟩
    obtain ⟨hq,_,hD,_,_⟩ := marks.chord_read t (hJ ht)
    change x = marks.q t at hx
    have hqx : x ∈ J := by
      refine hx.symm ▸ ⟨(div_nonneg (Nat.cast_nonneg _) hkR.le).trans hq.1,
        hq.2.trans ((div_le_one₀ hkR).mpr (by exact_mod_cast j.isLt))⟩
    exact ⟨⟨(neg_neg_of_pos data.width_pos).trans_le hqx.1,
       hqx.2.trans_lt (lt_add_of_pos_right _ data.width_pos)⟩,
      ⟨(neg_neg_of_pos data.width_pos).trans_le hy.1,
        hy.2.trans_lt (hD.trans_le (min_le_left ..))⟩⟩
  obtain ⟨C,_,hFaces,hUnion,hInter,hDiag,hHoriz,hVert⟩ :=
    exists_native_subchord_twoTriangles hW (data.forward i).1
      (fun z hz ↦ ((data.forward i).2.1 z hz).1)
      (fun t ht ↦ (marks.regular t ht).1) (fun t ht ↦ (marks.regular t ht).2.1)
      (fun t ht ↦ (marks.regular t ht).2.2)
      (fun t ht ↦ (marks.chord_read t ht).2.2.2.1.symm) h₀ h₁ hOrder
      (fun t ht ↦ (marks.chord_read t ht).2.1) hRegion hI
  let d₀ := data.P i ∘ C
  let d₁ := d₀ ∘ radialWedgeFlip
  let d : Fin 2 → Plane → ℂ := ![d₀,d₁]
  have hAll (v : Fin 2) : ∃ V : Set Plane, IsOpen V ∧ Δ ⊆ V ∧ ContDiffOn ℝ 2 (d v) V ∧
      IsClosedEmbedding (fun z : Δ ↦ d v z.val) ∧
      ∀ z ∈ Δ, Injective (fderiv ℝ (d v) z) := by
    apply hFaces
    fin_cases v
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (mem_singleton _)
  have hCov : (⋃ v, d v '' Δ) = (data.P i) '' Z := by
    rw [← hUnion]
    ext z
    constructor
    · intro hz
      obtain ⟨v,hv⟩ := mem_iUnion.mp hz
      fin_cases v
      · exact Or.inl hv
      · exact Or.inr hv
    · rintro (hz | hz)
      · exact mem_iUnion.mpr ⟨0,hz⟩
      · exact mem_iUnion.mpr ⟨1,hz⟩
  obtain ⟨L,hEmb,hPanel,hProj,hEq,hDepth⟩ :=
    data.exists_markedSubchord_materialTriangles hk hRead i j marks h₀ h₁ hOrder.le d
      (fun v ↦ by obtain ⟨_,_,_,_,h,_⟩ := hAll v; exact h) hI hCov
  exact ⟨C,hAll,hUnion,hInter,hDiag,hHoriz,hVert,L,hEmb,hPanel,hProj,hEq,hDepth⟩

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
