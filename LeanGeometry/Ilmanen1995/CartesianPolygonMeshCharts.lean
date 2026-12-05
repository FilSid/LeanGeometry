module

public import LeanGeometry.Ilmanen1995.OrientedMeshCollarGluing
public import LeanGeometry.Ilmanen1995.CollarOuterJordanRegion

/-! # Smooth charts on the actual polygon-collar triangles -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Geometry Set Topology
open scoped ContDiff Topology

local notation "Plane" => Schoenflies.Plane
local notation "Param" => ℝ × ℝ
local notation "Circle₁" => AddCircle (1 : ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Δ" => standardCoordinateTriangle
local notation "std" => Module.Basis.finTwoProd ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Param)

/-- The actual, positively ordered triangular faces of a pure core cover
its entire geometric realization, including all lower-dimensional faces. -/
public theorem iUnion_planarMeshTriangle_eq_space_of_pure
    (J : SimplicialComplex ℝ Param)
    (hPure : ∀ s ∈ J.faces, ∃ t ∈ J.faces, s ⊆ t ∧ t.card = 3) :
    (⋃ f : PlanarMeshFace J, planarMeshTriangle (fun j ↦ (planarMeshPositiveVertices J f j).val) '' Δ) =
      J.space := by
  ext y
  simp only [mem_iUnion,SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨f,hf⟩
    rw [planarMeshTriangle_image_eq_mesh_face J f.property.1 (planarMeshPositiveVertices J f)] at hf
    exact ⟨f.val,f.property.1,hf⟩
  · rintro ⟨s,hs,hy⟩
    obtain ⟨t,ht,hst,hCard⟩ := hPure s hs
    let f : PlanarMeshFace J := ⟨t,ht,hCard⟩
    refine ⟨f,?_⟩
    rw [planarMeshTriangle_image_eq_mesh_face J ht (planarMeshPositiveVertices J f)]
    exact convexHull_mono (Finset.coe_subset.mpr hst) hy

public theorem cartesianMeshCollarFace_union {Chord : Type*}
    (o : Plane ≃L[ℝ] Param) (d : OpenPartialHomeomorph Plane (Circle₁ × ℝ))
    (J : SimplicialComplex ℝ Param)
    (hPure : ∀ s ∈ J.faces, ∃ t ∈ J.faces, s ⊆ t ∧ t.card = 3)
    (u v : Chord → Plane) (g : Circle₁ → ℝ)
    (hBand : (⋃ f : Chord, periodicCollarBandFace d (u f) (v f) false '' Δ ∪
      periodicCollarBandFace d (u f) (v f) true '' Δ) = collarGraphStrip d g) :
    (⋃ a, cartesianMeshCollarFace o d J u v a '' Δ) = J.space ∪ o '' collarGraphStrip d g := by
  have hImage (f : Chord) (b : Bool) :
      cartesianMeshCollarFace o d J u v (.inr (f,b)) '' Δ =
        o '' (periodicCollarBandFace d (u f) (v f) b '' Δ) := by
    let F := periodicCollarBandFace d (u f) (v f) b
    calc
      (o ∘ orientPeriodicCollarChart o d F) '' Δ =
          o '' (orientPeriodicCollarChart o d F '' Δ) := (image_image o _ Δ).symm
      _ = o '' (F '' Δ) := congrArg (image o) (orientPeriodicCollarChart_image_triangle o d F)
  rw [← iUnion_planarMeshTriangle_eq_space_of_pure J hPure,← hBand]
  ext y
  simp only [mem_iUnion,mem_union]
  constructor
  · rintro ⟨a,hy⟩
    cases a with
    | inl a => exact Or.inl ⟨a,hy⟩
    | inr a =>
      rcases a with ⟨f,b⟩
      rw [hImage] at hy
      obtain ⟨z,hz,rfl⟩ := hy
      refine Or.inr ⟨z,mem_iUnion.mpr ⟨f,?_⟩,rfl⟩
      cases b
      · exact Or.inl hz
      · exact Or.inr hz
  · rintro (⟨a,ha⟩ | ⟨z,hz,rfl⟩)
    · exact ⟨.inl a,ha⟩
    · obtain ⟨f,hf⟩ := mem_iUnion.mp hz
      rcases hf with h | h
      · refine ⟨.inr (f,false),?_⟩
        rw [hImage]
        exact mem_image_of_mem _ h
      · refine ⟨.inr (f,true),?_⟩
        rw [hImage]
        exact mem_image_of_mem _ h

private theorem cartesian_basis_det_eq_linear_det (M : Param →L[ℝ] Param) :
    (std).det (fun j ↦ M (frame j)) = M.toLinearMap.det := by
  have h : (fun j ↦ M (frame j)) = M.toLinearMap ∘ std := by
    funext j
    fin_cases j <;> simp
  rw [h,Module.Basis.det_comp,Module.Basis.det_self,mul_one]

private theorem injOn_meshCoreChart (J : SimplicialComplex ℝ Param) (f : PlanarMeshFace J) :
    InjOn (planarMeshTriangle (fun j ↦ (planarMeshPositiveVertices J f j).val)) Δ := by
  let v (i : Fin 3) := (planarMeshPositiveVertices J f i).val
  obtain ⟨e,he⟩ := exists_standardCoordinateTriangle_homeomorph_convexHull v
    ((J.indep f.property.1).comp_embedding (planarMeshPositiveVertices J f).toEmbedding)
  intro x hx y hy hxy
  have hE (z : Δ) : (e z).val = planarMeshTriangle v z.val :=
    (he z).trans (planarMeshTriangle_apply v z.val).symm
  have h : e (⟨x,hx⟩ : Δ) = e ⟨y,hy⟩ := Subtype.ext (by simpa only [hE] using hxy)
  exact congrArg Subtype.val (e.injective h)

/-- The actual combined charts are smooth near their closed simplices,
injective on each simplex and positively oriented at every point of it. -/
public theorem cartesianMeshCollarFace_properties {Chord : Type*}
    (o : Plane ≃L[ℝ] Param) (d : OpenPartialHomeomorph Plane (Circle₁ × ℝ))
    (J : SimplicialComplex ℝ Param) (u v : Chord → Plane)
    (hZero : ∀ θ : Circle₁, (θ,0) ∈ d.target)
    (hAngle : ContDiffOn ℝ 1
      (fun x ↦ (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero) (d x).1 : ℂ))
      d.source)
    (hHeight : ContDiffOn ℝ 1 (fun x ↦ (d x).2) d.source)
    (hInverse : ContDiffOn ℝ 1 (fun z : Param ↦ d.symm ((z.1 : Circle₁),z.2))
      {z : Param | ((z.1 : Circle₁),z.2) ∈ d.target})
    (hLift : ∀ f : Chord, ∃ a : ℝ,
      MapsTo (lineMap (u f) (v f)) I (realPeriodicCollar d a).source ∧
      (∀ t ∈ I, 0 < deriv (fun w ↦ (realPeriodicCollar d a (lineMap (u f) (v f) w)).1) t) ∧
      (∀ t ∈ I, (realPeriodicCollar d a (lineMap (u f) (v f) t)).2 < 0) ∧
      (∀ t ∈ I, {(realPeriodicCollar d a (lineMap (u f) (v f) t)).1} ×ˢ
        Icc (realPeriodicCollar d a (lineMap (u f) (v f) t)).2 0 ⊆ (realPeriodicCollar d a).target))
    (hCharts : ∀ f : Chord, ∀ b : Bool,
      let Q := periodicCollarBandFace d (u f) (v f) b
      ∃ U : Set Param, IsOpen U ∧ Δ ⊆ U ∧ ContDiffOn ℝ 2 Q U ∧
        IsClosedEmbedding (fun z : Δ ↦ Q z.val) ∧ ∀ z ∈ Δ, Injective (fderiv ℝ Q z)) :
    let T := PlanarMeshFace J ⊕ (Chord × Bool)
    let chart := cartesianMeshCollarFace o d J u v
    (∀ i : T, ∃ U, IsOpen U ∧ Δ ⊆ U ∧ ContDiffOn ℝ 2 (chart i) U) ∧
      (∀ i : T, InjOn (chart i) Δ) ∧
      ∀ i : T, ∀ z ∈ Δ, 0 < (std).det (fun j ↦ fderiv ℝ (chart i) z (frame j)) := by
  intro T chart
  have hEach (i : T) : (∃ U, IsOpen U ∧ Δ ⊆ U ∧ ContDiffOn ℝ 2 (chart i) U) ∧
      (InjOn (chart i) Δ) ∧
      ∀ z ∈ Δ, 0 < (std).det (fun j ↦ fderiv ℝ (chart i) z (frame j)) := by
    rcases i with a | ⟨f,b⟩
    · let V (i : Fin 3) := (planarMeshPositiveVertices J a i).val
      refine ⟨⟨univ,isOpen_univ,subset_univ _,
        ((contDiff_planarMeshTriangle V).of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).contDiffOn⟩,
        injOn_meshCoreChart J a,?_⟩
      intro z _
      change 0 < (std).det ![fderiv ℝ (planarMeshTriangle V) z (1,0),
        fderiv ℝ (planarMeshTriangle V) z (0,1)]
      rw [basis_det_fderiv_planarMeshTriangle]
      exact planarMeshPositiveVertices_cross_pos J a
    · let H := periodicCollarBandFace d (u f) (v f) b
      let Q := orientPeriodicCollarChart o d H
      obtain ⟨a,hChord,hLong,hDepth,hFiber⟩ := hLift f
      obtain ⟨V,hV,hΔ,hQ,hEmb,_⟩ :=
        orientPeriodicCollarChart_preserves_triangle_chart o d (by decide : (2 : ℕ∞ω) ≠ 0) (hCharts f b)
      have hMem : H ∈ ({periodicCollarChordBand d (u f) (v f),
          periodicCollarChordBand d (u f) (v f) ∘ radialWedgeFlip} : Set (Param → Plane)) := by
        cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hPos :=
        oriented_periodicCollarChordBand_two_triangles_positive o d hZero hAngle
          hHeight hInverse a (u f) (v f) hChord hLong hDepth hFiber H hMem
      refine ⟨⟨V,hV,hΔ,o.contDiff.comp_contDiffOn hQ⟩,?_,?_⟩
      · intro x hx y hy hxy
        have h : Q x = Q y := o.injective hxy
        exact congrArg Subtype.val (hEmb.injective (show Q ((⟨x,hx⟩ : Δ).val) =
          Q ((⟨y,hy⟩ : Δ).val) from h))
      · intro z hz
        change 0 < (std).det (fun j ↦ fderiv ℝ (o ∘ Q) z (frame j))
        rw [cartesian_basis_det_eq_linear_det]
        exact hPos z hz
  exact ⟨fun i ↦ (hEach i).1,fun i ↦ (hEach i).2.1,fun i ↦ (hEach i).2.2⟩

end LeanGeometry.Ilmanen1995
