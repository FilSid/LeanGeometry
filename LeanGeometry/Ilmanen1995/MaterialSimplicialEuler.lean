module

public import LeanGeometry.Ilmanen1995.MaterialTriangleRealization
public import LeanGeometry.Ilmanen1995.CompactSurfaceGenus
public import LeanGeometry.Ilmanen1995.SimplicialEulerGluing
import DifferentialGeometry.Topology.SimplicialComplex.GeometricEulerCharacteristic
import Mathlib.Tactic.Abel

/-! # The singular Euler characteristic of material simplex charts -/

namespace LeanGeometry.Ilmanen1995

open Set DifferentialGeometry.Topology.SimplicialComplex

universe u

/-- The homological Euler characteristic of a geometric complex with no
simplices above dimension two is its vertex, edge and triangle count. -/
public theorem materialEulerCharacteristic_geometricSpace_eq_geometricSurfaceEuler
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Geometry.SimplicialComplex ℝ V) [Finite K.faces]
    (hDim : ∀ σ ∈ K.faces, σ.card ≤ 3) :
    materialEulerCharacteristic K.space = geometricSurfaceEuler K := by
  have hχ := eulerChar_geometricSpace_eq_faceEulerChar K (ULift.{u} (ZMod 2))
  change materialEulerCharacteristic K.space = _ at hχ
  have hcount (n : ℕ) : facesOfCard K.toPreAbstractSimplicialComplex n =
      geometricFacesOfCard K n := by
    ext σ
    simp only [mem_facesOfCard, mem_geometricFacesOfCard]
    rfl
  simpa only [geometricSurfaceEuler, hcount] using
    hχ.trans (faceEulerChar_eq_of_card_le_three _ hDim)

/-- Genuine simplex charts, with matching material intersections, realize
an intrinsic material singular Euler characteristic equal to V-E+F. -/
public theorem materialEulerCharacteristic_eq_geometricSurfaceEuler_of_charts
    {V M : Type u} {I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [T2Space M] [Finite I]
    (K : Geometry.SimplicialComplex ℝ V) [Finite K.faces]
    (hDim : ∀ σ ∈ K.faces, σ.card ≤ 3) (t : I → Finset V)
    (ht : ∀ i, t i ∈ K.faces) (hK : K.space = ⋃ i, convexHull ℝ (t i : Set V))
    (f : ∀ i, convexHull ℝ (t i : Set V) → M)
    (hf : ∀ i, Continuous (f i)) (hi : ∀ i, Function.Injective (f i))
    (hagrees : ∀ i j x (hx : x ∈ convexHull ℝ (t i : Set V))
        (hy : x ∈ convexHull ℝ (t j : Set V)), f i ⟨x, hx⟩ = f j ⟨x, hy⟩)
    (hmeet : ∀ i j, range (f i) ∩ range (f j) =
        f i '' {x | x.val ∈ convexHull ℝ (t i ∩ t j : Set V)})
    {P : Set M} (hP : P = ⋃ i, range (f i)) :
    materialEulerCharacteristic P = geometricSurfaceEuler K := by
  obtain ⟨e, _⟩ := exists_homeomorph_simplicialComplex_of_charts K t ht hK f hf hi hagrees hmeet hP
  exact (materialEulerCharacteristic_congr e.symm).trans
    (materialEulerCharacteristic_geometricSpace_eq_geometricSurfaceEuler K hDim)

/-- Computation on the actual material cut when its true simplex incidences
and labels are supplied. The characteristic is singular homology over F₂. -/
public theorem MaterialCutTriangles.materialEulerCharacteristic_eq_euler_of_geometricIncidence
    {V M : Type u} {E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [T2Space M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℕ → OpenPartialHomeomorph M (ℝ × ℝ)} {p : ℕ → (ℝ × ℝ) → M} {X : M → E}
    {cut : Set M} (d : MaterialCutTriangles a p X cut)
    (hp : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (K : Geometry.SimplicialComplex ℝ V) [Finite K.faces]
    (t : Fin d.faces → Finset V) (vertices : ∀ i, Fin 3 ≃ (t i))
    (hface : ∀ i, t i ∈ K.faces) (hmax : ∀ s ∈ K.faces, ∃ i, s ⊆ t i)
    (hcompat : ∀ i j (z q : standardCoordinateTriangle),
      p (d.chart i) (d.param i z.val) = p (d.chart j) (d.param j q.val) ↔
      (1-z.val.1-z.val.2) • (vertices i 0).val + z.val.1 • (vertices i 1).val + z.val.2 • (vertices i 2).val =
        (1-q.val.1-q.val.2) • (vertices j 0).val + q.val.1 • (vertices j 1).val + q.val.2 • (vertices j 2).val)
    (hv : geometricFacesOfCard K 1 ≃ (Fin d.interiorVertices ⊕ Fin d.boundaryVertices))
    (he : geometricFacesOfCard K 2 ≃ (Fin d.interiorEdges ⊕ Fin d.boundaryEdges))
    (hf : geometricFacesOfCard K 3 ≃ Fin d.faces) :
    materialEulerCharacteristic cut = d.euler := by
  obtain ⟨e, _⟩ := d.exists_homeomorph_simplicialComplex hp K t vertices hface hmax hcompat
  have hDim (σ : Finset V) (hσ : σ ∈ K.faces) : σ.card ≤ 3 := by
    obtain ⟨i, hi⟩ := hmax σ hσ
    have ht : (t i).card = 3 := by
      simpa using (Fintype.card_congr (vertices i)).symm
    exact (Finset.card_le_card hi).trans_eq ht
  have hχ := (materialEulerCharacteristic_congr e.symm).trans
    (materialEulerCharacteristic_geometricSpace_eq_geometricSurfaceEuler K hDim)
  have hV : (geometricFacesOfCard K 1).card = d.interiorVertices + d.boundaryVertices := by
    simpa using Fintype.card_congr hv
  have hE : (geometricFacesOfCard K 2).card = d.interiorEdges + d.boundaryEdges := by
    simpa using Fintype.card_congr he
  have hF : (geometricFacesOfCard K 3).card = d.faces := by
    simpa using Fintype.card_congr hf
  rw [hχ, geometricSurfaceEuler, hV, hE, hF]
  simp only [MaterialCutTriangles.euler, Nat.cast_add]
  abel

end LeanGeometry.Ilmanen1995
