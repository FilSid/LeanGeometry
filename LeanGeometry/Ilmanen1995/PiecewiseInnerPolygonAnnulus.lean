module

public import LeanGeometry.Ilmanen1995.PiecewiseLongitudinalPolygon
public import LeanGeometry.Ilmanen1995.CollarOuterJordanRegion

/-! # A polygonal inner wall and the exact annulus in a piecewise regular collar -/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology Filter Schoenflies AffineMap
open scoped ContDiff Topology unitInterval

local notation "S¹" => AddCircle (1 : ℝ)
local notation "Plane" => Schoenflies.Plane

/-- The polygonal wall with its actual collar heights and real phases on
the positively directed affine chords. The interpolation uses the same
signed coordinates as the wall, including at the terminal phase. -/
public structure PiecewiseCollarPolygon
    (e : OpenPartialHomeomorph Plane (S¹ × ℝ)) (R h : ℝ) (m : ℕ) where
  polygon : PrePolygon m
  height : S¹ → ℝ
  continuousHeight : Continuous height
  height_mem : ∀ θ, height θ ∈ Ioo (-R) 0
  vertex_eq : ∀ i : Fin (m+3), polygon.vertex (ZMod.finEquiv (m+3) i) =
    e.symm ((((i.val : ℝ) / ((m+3 : ℕ) : ℝ) : ℝ) : S¹),h)
  wall_phase : ∀ i : Fin (m+3),
    let l : ℝ → Plane := lineMap
      (e.symm ((((i.val : ℝ) / ((m+3 : ℕ) : ℝ) : ℝ) : S¹),h))
      (e.symm (((((i.val+1 : ℕ) : ℝ) / ((m+3 : ℕ) : ℝ) : ℝ) : S¹),h))
    ∃ q : ℝ → ℝ, StrictMonoOn q (Icc 0 1) ∧
      q 0 = (i.val : ℝ) / ((m+3 : ℕ) : ℝ) ∧
      q 1 = ((i.val+1 : ℕ) : ℝ) / ((m+3 : ℕ) : ℝ) ∧
      q '' Icc 0 1 = Icc ((i.val : ℝ) / ((m+3 : ℕ) : ℝ))
        (((i.val+1 : ℕ) : ℝ) / ((m+3 : ℕ) : ℝ)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, l t = e.symm ((q t : S¹), height (q t : S¹))
  embedded : IsClosedEmbedding (collarGraphInterpolation e height)
  carrier : range (fun θ : S¹ ↦ collarGraphInterpolation e height (θ,0)) = polygon.carrier
  meet : closure (inside polygon.carrier) ∩ range (collarGraphInterpolation e height) = polygon.carrier
  fill : closure (inside polygon.carrier) ∪ range (collarGraphInterpolation e height) =
    closure (inside (range (fun θ : S¹ ↦ e.symm (θ,0))))
  triangulation : Geometry.SimplicialComplex ℝ Plane
  finiteFaces : triangulation.faces.Finite
  triangulation_space : triangulation.space = closure (inside polygon.carrier)

/-- Smooth longitudinal edge charts and monotone affine corner readouts
give a genuine polygon in the negative side of the specified collar.
The planar polygon uses the actual sampled points and straight chords.
The closed annulus uses the same outer parameter at every point, and
meets the filled polygonal core in precisely the inner boundary. -/
public theorem exists_eventually_piecewise_collarPolygon
    (e : OpenPartialHomeomorph Plane (S¹ × ℝ)) {R h : ℝ}
    (hR : 0 < R) (hBand : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ e.target) (hh : h ∈ Ioo (-R) 0)
    (hSeparating : IsSeparating (range (fun θ : S¹ ↦ e.symm (θ,0))))
    (hNegative : e.symm '' ((univ : Set S¹) ×ˢ Ioo (-R) 0) ⊆
      inside (range (fun θ : S¹ ↦ e.symm (θ,0))))
    (hCharts :
      let γ (t : ℝ) := e.symm ((t : S¹),h)
      let U := {y ∈ e.source | (e y).2 ∈ Ioo (-R) 0}
      ∀ x ∈ Icc (0 : ℝ) 1, ∃ (W : Set Plane) (q : Plane → ℝ), IsOpen W ∧
        γ x ∈ W ∧ W ⊆ U ∧ EqOn (fun y ↦ (q y : S¹)) (fun y ↦ (e y).1) W ∧
        q ∘ γ =ᶠ[𝓝 x] id ∧
        ((ContDiffOn ℝ 1 q W ∧ ∃ γ₀ : ℝ → Plane, ContDiff ℝ 1 γ₀ ∧ γ₀ =ᶠ[𝓝 x] γ) ∨
          ∃ (L : Plane →ᵃ[ℝ] ℝ) (k : ℝ → ℝ), EqOn q (k ∘ L) W ∧
            ContinuousOn k (L '' W) ∧ StrictMonoOn k (L '' W))) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, Nonempty (PiecewiseCollarPolygon e R h m) := by
  let Z := range (fun θ : S¹ ↦ e.symm (θ,0))
  let _ : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
  let γ (t : ℝ) := e.symm ((t : S¹),h)
  let U := {y ∈ e.source | (e y).2 ∈ Ioo (-R) 0}
  let ρ (y : Plane) := (e y).1
  have hTarget (t : ℝ) : ((t : S¹),h) ∈ e.target := hBand ⟨mem_univ _,hh.1,hh.2.trans hR⟩
  have hγ : Continuous γ := e.continuousOn_symm.comp_continuous
    ((AddCircle.continuous_mk' 1).prodMk continuous_const) hTarget
  have hClosed : γ 0 = γ 1 := by
    change e.symm (((0:ℝ):S¹),h) = e.symm (((1:ℝ):S¹),h)
    simp only [AddCircle.coe_zero,AddCircle.coe_period]
  have hρ : ContinuousOn ρ U := e.continuousOn.fst.mono (show U ⊆ e.source from fun _ hy ↦ hy.1)
  obtain ⟨N₀,hn0,hPoly⟩ :=
    exists_uniform_mesh_simple_inscribed_polygon_of_piecewise_readout_with_phases hγ hClosed ρ hρ hCharts
  refine ⟨N₀,fun m hm ↦ ?_⟩
  let N := m+3
  have hN : N₀ ≤ N := by dsimp [N]; omega
  have hNpos : 0 < N := by dsimp [N]; omega
  let _ : NeZero N := ⟨hNpos.ne'⟩
  let A := ZMod.finEquiv N
  let point (n : ℕ) := γ (n / (N : ℝ))
  let v (i : Fin N) := point i.val
  let C := ⋃ i : Fin N, segment ℝ (point i.val) (point (i.val+1))
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hNpos
  obtain ⟨hCU,hInc,⟨b,hb⟩,hPhase⟩ := hPoly N hN
  change C ⊆ U at hCU
  let b' : C ≃ₜ S¹ := b
  have hb' (z : C) : b' z = ρ z.val := hb z
  have read (t : ℝ) : ρ (γ t) = (t : S¹) := congrArg Prod.fst (e.right_inv (hTarget t))
  have hParam (i : Fin N) : (i.val : ℝ) / (N : ℝ) ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hNR.le,(div_lt_one hNR).mpr (by exact_mod_cast i.isLt)⟩
  have hv : Injective v := by
    intro a b he
    have hf := congrArg ρ he
    change ρ (γ ((a.val : ℝ)/(N : ℝ))) = ρ (γ ((b.val : ℝ)/(N : ℝ))) at hf
    rw [read,read] at hf
    have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
      (by simpa only [zero_add] using hParam a) (by simpa only [zero_add] using hParam b)).mp hf
    exact Fin.ext (by exact_mod_cast (div_left_inj₀ hNR.ne').mp h)
  have hNext (i : Fin N) : v (i+1) = point (i.val+1) := by
    change point (i+1 : Fin N).val = _
    rw [Fin.val_add,show (1 : Fin N).val = 1 from by dsimp [N]; simp]
    by_cases he : i.val+1 < N
    · rw [Nat.mod_eq_of_lt he]
    · have hi : i.val+1 = N := (Nat.succ_le_of_lt i.isLt).antisymm (le_of_not_gt he)
      rw [hi,Nat.mod_self]
      simp only [point,Nat.cast_zero,zero_div,div_self hNR.ne',hClosed]
  let P : PrePolygon m :=
    { vertex := v ∘ A.symm
      vertex_inj := hv.comp A.symm.injective
      edges_meet := fun i j hij ↦ by
        have hMeet := hInc (A.symm i) (A.symm j) (A.symm.injective.ne hij)
        change segment ℝ (v (A.symm i)) (v (A.symm (i+1))) ∩
          segment ℝ (v (A.symm j)) (v (A.symm (j+1))) ⊆
            {v (A.symm i),v (A.symm (i+1))}
        rw [map_add,map_one,hNext,map_add,map_one,hNext]
        exact hMeet.trans_subset inter_subset_left }
  have hEdge (i : ZMod N) : P.edge i =
      segment ℝ (point (A.symm i).val) (point ((A.symm i).val+1)) := by
    change segment ℝ (v (A.symm i)) (v (A.symm (i+1))) = _
    rw [map_add,map_one,hNext]
  have hC : P.carrier = C := by
    unfold C PrePolygon.carrier
    simp_rw [hEdge]
    exact A.symm.surjective.iUnion_comp
      (fun i : Fin N ↦ segment ℝ (point i.val) (point (i.val+1)))
  have hPS : P.carrier ⊆ e.source := fun _ hP ↦ (hCU (hC ▸ hP)).1
  have hPH : ∀ y ∈ P.carrier, (e y).2 ∈ Ioo (-R) 0 := fun _ hP ↦ (hCU (hC ▸ hP)).2
  have hNest : P.carrier ⊆ inside Z := by
    intro y hy
    let z := e y
    have hz : z ∈ (univ : Set S¹) ×ˢ Ioo (-R) 0 := ⟨mem_univ _,hPH y hy⟩
    exact hNegative ⟨z,hz,e.left_inv (hPS hy)⟩
  obtain ⟨g,hgC,hg,hc,hRange,hIn,hOut⟩ := exists_collarGraphStrip_of_inner_wall e hR hBand
    hPS hPH ((Homeomorph.setCongr hC).trans b') (fun x ↦ hb' ((Homeomorph.setCongr hC) x))
  let c (z : S¹ × I) := collarGraphInterpolation e g (z.1,z.2)
  have hAnnulus : IsClosedEmbedding c := hc
  have hWall : P.carrier = range (fun θ : S¹ ↦ e.symm (θ,g θ)) := by
    simpa only [collarGraphInterpolation,sub_zero,one_mul] using hIn.symm
  have hOutside : ∀ θ : S¹, e.symm (θ,0) ∈ outside P.carrier :=
    fun θ ↦ curve_subset_outside_of_subset_inside P.isSeparating_carrier hSeparating hNest (mem_range_self θ)
  have hIntersect := collarGraphStrip_inter_closed_inside_eq_inner e hR hBand g hgC hg hWall
    P.isSeparating_carrier ⟨0,hOutside 0⟩
  have hFilled := polygon_inside_union_collar_eq_closed_inside_zero e hR hBand g hgC hg hWall
    P.isSeparating_carrier hOutside
  obtain ⟨T,hT,hSpace,_⟩ := P.exists_simplicial_complex_inside
  refine ⟨⟨P,g,hgC,hg,?_,?_,hAnnulus,hIn,?_,?_,T,hT,hSpace⟩⟩
  · intro i
    change v (A.symm (A i)) = _
    rw [A.symm_apply_apply]
  · intro i
    obtain ⟨q,hMono,h0,h1,hImage,hProj⟩ := hPhase i
    refine ⟨q,hMono,h0,h1,hImage,?_⟩
    intro t ht
    let x := lineMap (point i.val) (point (i.val+1)) t
    have hxC : x ∈ C := mem_iUnion.mpr ⟨i,lineMap_mem_segment ℝ _ _ ht⟩
    have hxPhase : (q t : S¹) = (e x).1 := hProj ht
    have hxWall : x ∈ range (fun θ : S¹ ↦ e.symm (θ,g θ)) := hWall ▸ (hC.symm ▸ hxC)
    obtain ⟨θ,hθ⟩ := hxWall
    have hθTarget : (θ,g θ) ∈ e.target := hBand ⟨mem_univ _,(hg θ).1,(hg θ).2.trans hR⟩
    have hθRead : e x = (θ,g θ) := by rw [← hθ,e.right_inv hθTarget]
    change x = e.symm ((q t : S¹),g (q t : S¹))
    rw [hxPhase,hθRead]
    exact hθ.symm
  · rw [hRange,inter_comm]
    exact hIntersect
  · rw [hRange]
    exact hFilled.1

/-- Forgetting the per-chord real phases gives the closed annulus and
triangulated core at one sufficiently fine mesh. -/
public theorem exists_piecewise_inner_polygon_annulus
    (e : OpenPartialHomeomorph Plane (S¹ × ℝ)) {R h : ℝ}
    (hR : 0 < R) (hBand : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ e.target) (hh : h ∈ Ioo (-R) 0)
    (hSeparating : IsSeparating (range (fun θ : S¹ ↦ e.symm (θ,0))))
    (hNegative : e.symm '' ((univ : Set S¹) ×ˢ Ioo (-R) 0) ⊆
      inside (range (fun θ : S¹ ↦ e.symm (θ,0))))
    (hCharts :
      let γ (t : ℝ) := e.symm ((t : S¹),h)
      let U := {y ∈ e.source | (e y).2 ∈ Ioo (-R) 0}
      ∀ x ∈ Icc (0 : ℝ) 1, ∃ (W : Set Plane) (q : Plane → ℝ), IsOpen W ∧
        γ x ∈ W ∧ W ⊆ U ∧ EqOn (fun y ↦ (q y : S¹)) (fun y ↦ (e y).1) W ∧
        q ∘ γ =ᶠ[𝓝 x] id ∧
        ((ContDiffOn ℝ 1 q W ∧ ∃ γ₀ : ℝ → Plane, ContDiff ℝ 1 γ₀ ∧ γ₀ =ᶠ[𝓝 x] γ) ∨
          ∃ (L : Plane →ᵃ[ℝ] ℝ) (k : ℝ → ℝ), EqOn q (k ∘ L) W ∧
            ContinuousOn k (L '' W) ∧ StrictMonoOn k (L '' W))) :
    let Z := range (fun θ : S¹ ↦ e.symm (θ,0))
    ∃ m : ℕ, ∃ (P : PrePolygon m) (c : S¹ × I → Plane),
      (∀ i : Fin (m+3), P.vertex (ZMod.finEquiv (m+3) i) =
        e.symm ((((i.val : ℝ) / ((m+3 : ℕ) : ℝ) : ℝ) : S¹),h)) ∧
      IsClosedEmbedding c ∧
      (∀ θ : S¹, c (θ,1) = e.symm (θ,0)) ∧
      range (fun θ : S¹ ↦ c (θ,0)) = P.carrier ∧
      (closure (inside P.carrier) ∩ range c = P.carrier) ∧
      closure (inside P.carrier) ∪ range c = closure (inside Z) ∧
      ∃ T : Geometry.SimplicialComplex ℝ Plane,
        T.faces.Finite ∧ T.space = closure (inside P.carrier) := by
  intro Z
  obtain ⟨m₀,hMesh⟩ := exists_eventually_piecewise_collarPolygon e hR hBand hh hSeparating hNegative hCharts
  obtain ⟨mesh⟩ := hMesh m₀ le_rfl
  refine ⟨m₀,mesh.polygon,collarGraphInterpolation e mesh.height,mesh.vertex_eq,
    mesh.embedded,?_,mesh.carrier,mesh.meet,mesh.fill,mesh.triangulation,
    mesh.finiteFaces,mesh.triangulation_space⟩
  intro θ
  simp [collarGraphInterpolation]

end LeanGeometry.Ilmanen1995
