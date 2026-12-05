module

public import LeanGeometry.Ilmanen1995.MaterialSimplicialRealization
public import LeanGeometry.Ilmanen1995.RegularCutGeometry
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

/-! # The straight realization of material triangle charts -/

namespace LeanGeometry.Ilmanen1995

open Function Set

/-- The barycentric coordinate map is the homeomorphism from the closed
material parameter triangle to an affinely independent geometric triangle. -/
public theorem exists_standardCoordinateTriangle_homeomorph_convexHull
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : Fin 3 → V) (hv : AffineIndependent ℝ v) :
    ∃ e : standardCoordinateTriangle ≃ₜ convexHull ℝ (range v),
      ∀ z, (e z).val = (1 - z.val.1 - z.val.2) • v 0 + z.val.1 • v 1 + z.val.2 • v 2 := by
  classical
  let T : Affine.Simplex ℝ V 2 := ⟨v, hv⟩
  let w (z : ℝ × ℝ) : Fin 3 → ℝ := ![1-z.1-z.2, z.1, z.2]
  have hsum (z : ℝ × ℝ) : ∑ i, w z i = 1 := by
    rw [Fin.sum_univ_three]
    change (1-z.1-z.2) + z.1 + z.2 = 1
    ring
  have hdef (z : ℝ × ℝ) :
      Finset.univ.affineCombination ℝ v (w z) = (1-z.1-z.2) • v 0 + z.1 • v 1 + z.2 • v 2 := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ (hsum z)]
    simp [w, Fin.sum_univ_three]
  let b (z : standardCoordinateTriangle) : {x // x ∈ convexHull ℝ (range v)} :=
    ⟨Finset.univ.affineCombination ℝ v (w z.val), by
      change Finset.univ.affineCombination ℝ T.points (w z.val) ∈ convexHull ℝ (range T.points)
      rw [T.convexHull_eq_closedInterior, Affine.Simplex.affineCombination_mem_closedInterior_iff (hsum z.val)]
      have h : (0 ≤ z.val.1 ∧ z.val.1 ≤ 1) ∧ (0 ≤ z.val.2 ∧ z.val.2 ≤ 1-z.val.1) := z.property
      simpa [w, Fin.forall_fin_succ] using
        And.intro (And.intro (by linarith : 0 ≤ 1-z.val.1-z.val.2)
          (by linarith : 1-z.val.1-z.val.2 ≤ 1)) <|
          And.intro h.1 (And.intro h.2.1 (by linarith : z.val.2 ≤ 1))⟩
  have hinj : Injective b := by
    intro z q h
    have heq := (hv.affineCombination_eq_iff_eq (hsum z.val) (hsum q.val)).mp (congrArg Subtype.val h)
    apply Subtype.ext
    exact Prod.ext (heq 1 (Finset.mem_univ _)) (heq 2 (Finset.mem_univ _))
  have hsurj : Surjective b := by
    intro x
    have hx : x.val ∈ T.closedInterior := T.convexHull_eq_closedInterior ▸ x.property
    obtain ⟨a, ha, hax⟩ :=
      eq_affineCombination_of_mem_affineSpan_of_fintype (T.closedInterior_subset_affineSpan hx)
    have hpos : ∀ i, a i ∈ Icc (0 : ℝ) 1 := by
      rw [hax, Affine.Simplex.affineCombination_mem_closedInterior_iff ha] at hx
      exact hx
    have hsum' : a 0 + a 1 + a 2 = 1 := by
      change ∑ i : Fin 3, a i = 1 at ha
      simpa only [Fin.sum_univ_three] using ha
    have hweights : w (a 1, a 2) = a := by
      funext i
      fin_cases i
      · change 1-a 1-a 2 = a 0
        linarith
      · rfl
      · rfl
    refine ⟨⟨(a 1, a 2), hpos 1, (hpos 2).1, ?_⟩, ?_⟩
    · have h₀ := (hpos 0).1
      change a 2 ≤ 1-a 1
      linarith
    · apply Subtype.ext
      change Finset.univ.affineCombination ℝ v (w (a 1, a 2)) = x.val
      rw [hweights]
      exact hax.symm
  have hcont : Continuous b := by
    apply Continuous.subtype_mk
    change Continuous (fun z : standardCoordinateTriangle ↦ Finset.univ.affineCombination ℝ v (w z.val))
    simp_rw [hdef]
    fun_prop
  let : CompactSpace standardCoordinateTriangle := isCompact_iff_compactSpace.mp isCompact_standardCoordinateTriangle
  let e : standardCoordinateTriangle ≃ convexHull ℝ (range v) := Equiv.ofBijective b ⟨hinj, hsurj⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hcont, fun z ↦ hdef z.val⟩


/-- A combinatorial identification of the actual material triangle charts
gives a homeomorphism from the straight simplicial realization to the
material cut. The given chart atlas supplies continuity and injectivity,
and the Euler count plays no role in the construction. -/
public theorem MaterialCutTriangles.exists_homeomorph_simplicialComplex
    {V M E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [T2Space M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℕ → OpenPartialHomeomorph M (ℝ × ℝ)} {p : ℕ → (ℝ × ℝ) → M} {X : M → E}
    {cut : Set M} (d : MaterialCutTriangles a p X cut)
    (hp : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (K : Geometry.SimplicialComplex ℝ V) (t : Fin d.faces → Finset V)
    (vertices : ∀ i, Fin 3 ≃ (t i)) (hface : ∀ i, t i ∈ K.faces)
    (hmax : ∀ s ∈ K.faces, ∃ i, s ⊆ t i)
    (hcompat : ∀ i j (z q : standardCoordinateTriangle),
      p (d.chart i) (d.param i z.val) = p (d.chart j) (d.param j q.val) ↔
      (1-z.val.1-z.val.2) • (vertices i 0).val + z.val.1 • (vertices i 1).val + z.val.2 • (vertices i 2).val =
        (1-q.val.1-q.val.2) • (vertices j 0).val + q.val.1 • (vertices j 1).val + q.val.2 • (vertices j 2).val) :
    ∃ e : K.space ≃ₜ cut, ∀ i (z : standardCoordinateTriangle), ∃ hmem :
      (1-z.val.1-z.val.2) • (vertices i 0).val + z.val.1 • (vertices i 1).val + z.val.2 • (vertices i 2).val ∈ K.space,
      (e ⟨_, hmem⟩).val = p (d.chart i) (d.param i z.val) := by
  classical
  let v (i : Fin d.faces) (k : Fin 3) : V := (vertices i k).val
  let s (i : Fin d.faces) : Set V := convexHull ℝ (range (v i))
  let point (i : Fin d.faces) (z : standardCoordinateTriangle) : M :=
    p (d.chart i) (d.param i z.val)
  let coord (i : Fin d.faces) (z : standardCoordinateTriangle) : V :=
    (1-z.val.1-z.val.2) • v i 0 + z.val.1 • v i 1 + z.val.2 • v i 2
  have hset (i : Fin d.faces) : (t i : Set V) = range (v i) := by
    ext x
    exact ⟨fun hx ↦ ⟨(vertices i).symm ⟨x, hx⟩, congrArg Subtype.val ((vertices i).apply_symm_apply _)⟩,
      fun ⟨k, hk⟩ ↦ hk ▸ (vertices i k).property⟩
  have hInd (i : Fin d.faces) : AffineIndependent ℝ (v i) :=
    (K.indep (hface i)).comp_embedding (vertices i).toEmbedding
  choose triangle triangle_eq using fun i ↦
    exists_standardCoordinateTriangle_homeomorph_convexHull (v i) (hInd i)
  let f (i : Fin d.faces) (x : s i) := point i ((triangle i).symm x)
  have hfChar (i : Fin d.faces) (z : standardCoordinateTriangle) :
      f i (triangle i z) = point i z := by simp only [f, Homeomorph.symm_apply_apply]
  have hCoordSymm (i : Fin d.faces) (x : s i) : coord i ((triangle i).symm x) = x.val := by
    have hh : (triangle i ((triangle i).symm x)).val = coord i ((triangle i).symm x) := triangle_eq _ _
    rw [Homeomorph.apply_symm_apply] at hh
    exact hh.symm
  have hcoinc (i j : Fin d.faces) (x : s i) (y : s j) : f i x = f j y ↔ x.val = y.val := by
    change point i ((triangle i).symm x) = point j ((triangle j).symm y) ↔ _
    have hh : point i ((triangle i).symm x) = point j ((triangle j).symm y) ↔
        coord i ((triangle i).symm x) = coord j ((triangle j).symm y) :=
      hcompat i j ((triangle i).symm x) ((triangle j).symm y)
    rwa [hCoordSymm, hCoordSymm] at hh
  have hmeet (i j : Fin d.faces) : range (f i) ∩ range (f j) = f i '' {x | x.val ∈ s j} := by
    ext m
    constructor
    · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
      have hxy := (hcoinc i j x y).mp hy.symm
      exact ⟨x, show x.val ∈ s j by rw [hxy]; exact y.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_range_self x, ⟨⟨x.val, hx⟩, (hcoinc i j x ⟨x.val, hx⟩).mpr rfl |>.symm⟩⟩
  have hcontPoint (i : Fin d.faces) : Continuous (point i) := by
    have hcontParam : ContinuousOn (d.param i) standardCoordinateTriangle :=
      (d.smoothParam i).continuous.continuousOn
    have hcontChart : ContinuousOn (p (d.chart i)) (a (d.chart i)).target :=
      (a (d.chart i)).symm.continuousOn.congr (hp (d.chart i))
    exact (continuousOn_iff_continuous_domRestrict.mp
      (hcontChart.comp hcontParam (d.intoChart i)) : Continuous (point i))
  have hspace : K.space = ⋃ i, s i := by
    ext x
    constructor
    · intro hx
      obtain ⟨r, hr, hxr⟩ := K.mem_space_iff.mp hx
      obtain ⟨i, hi⟩ := hmax r hr
      have himg : x ∈ convexHull ℝ (t i : Set V) :=
        convexHull_mono (Finset.coe_subset.mpr hi) hxr
      exact mem_iUnion.mpr ⟨i, show x ∈ convexHull ℝ (range (v i)) by rwa [← hset i]⟩
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      apply K.convexHull_subset_space (hface i)
      rw [hset i]
      exact hxi
  have hcut : cut = ⋃ i, range (f i) := by
    refine d.cover.trans ?_
    ext x
    simp only [mem_iUnion]
    apply exists_congr
    intro i
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨triangle i ⟨z, hz⟩, hfChar i ⟨z, hz⟩⟩
    · rintro ⟨q, rfl⟩
      exact ⟨((triangle i).symm q).val, ((triangle i).symm q).property, rfl⟩
  obtain ⟨e, he⟩ := exists_homeomorph_iUnion_of_compact_pieces s
    (fun i ↦ (finite_range (v i)).isCompact_convexHull ℝ) f
    (fun i ↦ (hcontPoint i).comp (triangle i).symm.continuous)
    (fun i x y h ↦ Subtype.ext ((hcoinc i i x y).mp h))
    (fun i j x hx hy ↦ (hcoinc i j ⟨x, hx⟩ ⟨x, hy⟩).mpr rfl) hmeet
  refine ⟨((Homeomorph.setCongr hspace).trans e).trans (Homeomorph.setCongr hcut.symm), ?_⟩
  intro i z
  have hEq : (triangle i z).val = coord i z := triangle_eq i z
  have hm : coord i z ∈ ⋃ j, s j := mem_iUnion.mpr ⟨i, by rw [← hEq]; exact (triangle i z).property⟩
  refine ⟨hspace.symm ▸ hm, ?_⟩
  have hfz := (he i (triangle i z)).trans (hfChar i z)
  change (e ⟨coord i z, hm⟩).val = point i z
  have hsrc : (⟨coord i z, hm⟩ : (⋃ j, s j : Set V)) =
      ⟨(triangle i z).val, mem_iUnion.mpr ⟨i, (triangle i z).property⟩⟩ := Subtype.ext hEq.symm
  rw [hsrc]
  exact hfz

end LeanGeometry.Ilmanen1995
