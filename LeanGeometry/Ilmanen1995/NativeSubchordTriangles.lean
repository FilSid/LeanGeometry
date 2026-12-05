module

public import LeanGeometry.Ilmanen1995.NativeSubchordForwardPanel
public import LeanGeometry.Ilmanen1995.PhaseCorrectedChordTriangles

/-! # The two physical triangles of one actual refined subchord panel -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set Topology
open scoped ContDiff

local notation "Plane" => ℝ × ℝ
local notation "J" => Icc (0 : ℝ) 1
local notation "Square" => J ×ˢ J
local notation "Δ" => standardCoordinateTriangle

/-- Split the actual variable-depth subchord panel into two regular
(C^2) triangles. The lower triangle keeps the affine restricted
chord. The other triangle reads the original phase in reverse along
its lower edge. Each triangle carries its incident corner normal,
and their common edge is exactly the shared diagonal. -/
public theorem exists_native_subchord_twoTriangles
    {P : Plane → ℂ} {W : Set Plane} (hW : IsOpen W) (hP : ContDiffOn ℝ 2 P W)
    (hReg : ∀ z ∈ W, Injective (fderiv ℝ P z))
    {q D : ℝ → ℝ} (hQ : ∀ t ∈ J, ContDiffAt ℝ 2 q t) (hD : ∀ t ∈ J, ContDiffAt ℝ 2 D t)
    (hDeriv : ∀ t ∈ J, 0 < deriv q t)
    {u v : ℂ} (hChord : ∀ t ∈ J, P (q t,D t) = lineMap u v t)
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a < b)
    (hDpos : ∀ t ∈ J, 0 < D t)
    (hRegion : {w | ∃ t ∈ Icc a b, w.1 = q t ∧ w.2 ∈ Icc 0 (D t)} ⊆ W)
    (hInj : InjOn P {w | ∃ t ∈ Icc a b, w.1 = q t ∧ w.2 ∈ Icc 0 (D t)}) :
    ∃ K : Plane → Plane,
      let H := P ∘ K
      let G := H ∘ radialWedgeFlip
      K '' Square = {w | ∃ t ∈ Icc a b, w.1 = q t ∧ w.2 ∈ Icc 0 (D t)} ∧
      (∀ f ∈ ({H,G} : Set (Plane → ℂ)), ∃ V : Set Plane, IsOpen V ∧ Δ ⊆ V ∧
        ContDiffOn ℝ 2 f V ∧ IsClosedEmbedding (fun z : Δ ↦ f z.val) ∧
        ∀ z ∈ Δ, Injective (fderiv ℝ f z)) ∧
      H '' Δ ∪ G '' Δ = P '' {w | ∃ t ∈ Icc a b, w.1 = q t ∧ w.2 ∈ Icc 0 (D t)} ∧
      H '' Δ ∩ G '' Δ = (fun t : ℝ ↦ H (t,1-t)) '' J ∧
      (∀ t : ℝ, H (1-t,t) = G (t,1-t)) ∧
      (∀ t ∈ J, H (t,0) = lineMap (lineMap u v a) (lineMap u v b) t ∧
        G (t,0) = P (lineMap (q a) (q b) (1-t),0)) ∧
      ∀ t : ℝ, H (0,t) = P (q a,(1-t)*D a) ∧ G (0,t) = P (q b,t*D b) := by
  obtain ⟨K,U,hU,hSq,hC,hE,hDer,hK,hEdges,hSides⟩ :=
    exists_native_subchord_forwardPanel_of_region hW hP hReg hQ hD hDeriv hChord ha hb hab
      hDpos hRegion hInj
  obtain ⟨hFaces,hUnion,hInter,hDiag⟩ :=
    closedSquareEmbedding_two_triangles hU hSq hC hE hDer
  refine ⟨K,hK,hFaces,hUnion.trans ?_,hInter,hDiag,?_,?_⟩
  · rw [Set.image_comp,hK]
  · intro t ht
    have ht' : 1-t ∈ J := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    have hFlip : radialWedgeFlip (t,0) = (1-t,1) := by simp [radialWedgeFlip]
    exact ⟨(hEdges t ht).1, (congrArg (P ∘ K) hFlip).trans (hEdges _ ht').2⟩
  · intro t
    have hFlip : radialWedgeFlip (0,t) = (1,1-t) := by simp [radialWedgeFlip]
    refine ⟨(hSides t).1,(congrArg (P ∘ K) hFlip).trans ?_⟩
    simpa only [sub_sub_cancel] using (hSides (1-t)).2

end LeanGeometry.Ilmanen1995
