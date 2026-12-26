module

public import LeanGeometry.Ilmanen1995.FiniteBoundarySeams
public import LeanGeometry.Ilmanen1995.InscribedPolygonCollar
public import DifferentialGeometry.External.ClassificationOfSurfaces.PrePolygonTriangulation
import Mathlib.Tactic.Linarith

open Set Function Filter Geometry
open scoped ContDiff Topology

namespace LeanGeometry.Ilmanen1995

local notation "Plane" => Schoenflies.Plane

private theorem next_mesh_eq_fin_add_one (m : ℕ) (i : Fin (m+3)) :
    finiteBoundaryNext (by omega : 0 < m+3) i = i+1 := by
  apply Fin.ext
  rw [Fin.val_add]
  have h₁ : ((1 : Fin (m+3)).val) = 1 := by simp
  rw [h₁]
  unfold finiteBoundaryNext
  split
  · rename_i h
    exact (Nat.mod_eq_of_lt h).symm
  · rename_i h
    have he : i.val+1 = m+3 := by have := i.isLt; omega
    simp [he]

/-- The built-in finite polygon triangulation realizes the exact closed bounded
Jordan region of the supplied actual simple edge cycle. -/
public theorem exists_inside_simplicial_complex_of_finitePolygon
    {m : ℕ} (v : Fin (m+3) → Plane) (hv : Injective v)
    (hMeet : ∀ i j : Fin (m+3), i ≠ j →
      segment ℝ (v i) (v (finiteBoundaryNext (by omega : 0 < m+3) i)) ∩
        segment ℝ (v j) (v (finiteBoundaryNext (by omega : 0 < m+3) j)) ⊆
        {v i,v (finiteBoundaryNext (by omega : 0 < m+3) i)}) :
    let C := ⋃ i : Fin (m+3), segment ℝ (v i) (v (finiteBoundaryNext (by omega : 0 < m+3) i))
    ∃ K : SimplicialComplex ℝ Plane, K.faces.Finite ∧ K.space = closure (Schoenflies.inside C) ∧
      frontier K.space = C ∧ ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3 := by
  intro C
  let F := ZMod.finEquiv (m+3)
  have hNext (i : ZMod (m+3)) :
      F.symm (i+1) = finiteBoundaryNext (by omega : 0 < m+3) (F.symm i) := by
    rw [map_add,map_one,next_mesh_eq_fin_add_one]
  let P : Schoenflies.PrePolygon m :=
    { vertex := v ∘ F.symm
      vertex_inj := hv.comp F.symm.injective
      edges_meet := fun i j hij ↦ by
        simp only [Function.comp_apply,hNext]
        exact hMeet (F.symm i) (F.symm j) (F.symm.injective.ne hij) }
  have hC : P.carrier = C := by
    ext z
    unfold Schoenflies.PrePolygon.carrier Schoenflies.PrePolygon.edge C
    simp only [P,Function.comp_apply,hNext,Set.mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨F.symm i,hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨F i,by simpa only [F.symm_apply_apply] using hi⟩
  obtain ⟨K,hFin,hSpace,hPure⟩ := P.exists_simplicial_complex_inside
  refine ⟨K,hFin,hSpace.trans (congrArg (fun s : Set Plane ↦ closure (Schoenflies.inside s)) hC),?_,hPure⟩
  obtain ⟨M,hM,hF⟩ := P.exists_triangle_mesh_inside
  rw [hSpace,← hM,hF,hC]

/-- A sufficiently fine actual inscribed polygon admits a finite geometric
triangulation of its genuine closed bounded Jordan side. -/
public theorem exists_uniform_mesh_inscribed_polygon_inside_complex
    {γ : ℝ → Plane} (hγ : ContDiff ℝ 1 γ) (hClosed : γ 0 = γ 1)
    {U : Set Plane} (ρ : Plane → AddCircle (1 : ℝ)) (hρ : ContinuousOn ρ U)
    (hCharts : ∀ x ∈ Icc (0 : ℝ) 1, ∃ (W : Set Plane) (q : Plane → ℝ), IsOpen W ∧
      γ x ∈ W ∧ W ⊆ U ∧ ContDiffOn ℝ 1 q W ∧
      EqOn (fun y ↦ (q y : AddCircle (1 : ℝ))) ρ W ∧ q ∘ γ =ᶠ[𝓝 x] id) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ m : ℕ, N₀ ≤ m+3 →
      let N := m+3
      let node := fun k : ℕ ↦ (k : ℝ) / (N : ℝ)
      let C := ⋃ i : Fin N, segment ℝ (γ (node i.val)) (γ (node (i.val+1)))
      C ⊆ U ∧ (∃ e : C ≃ₜ AddCircle (1 : ℝ), ∀ z : C, e z = ρ z.val) ∧
      ∃ K : SimplicialComplex ℝ Plane, K.faces.Finite ∧ K.space = closure (Schoenflies.inside C) ∧
        frontier K.space = C ∧ ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3 := by
  obtain ⟨N₀,hN₀,hMesh⟩ := exists_uniform_mesh_simple_inscribed_polygon hγ hClosed ρ hρ hCharts
  refine ⟨N₀,hN₀,fun m hm ↦ ?_⟩
  intro N node C
  have hN : 0 < N := by dsimp [N]; omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hRead (t : ℝ) (ht : t ∈ Icc 0 1) : ρ (γ t) = t := by
    obtain ⟨W,q,_,htW,_,_,hLift,hCore⟩ := hCharts t ht
    have hAt : q (γ t) = t := hCore.eq_of_nhds
    exact (hLift htW).symm.trans (congrArg ((↑) : ℝ → AddCircle (1 : ℝ)) hAt)
  have hNode (i : Fin N) : node i.val ∈ Ico (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hNr.le,(div_lt_iff₀ hNr).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast i.isLt
  let v (i : Fin N) := γ (node i.val)
  have hv : Injective v := by
    intro i j hij
    have h := congrArg ρ hij
    change ρ (γ (node i.val)) = ρ (γ (node j.val)) at h
    rw [hRead _ (Ico_subset_Icc_self (hNode i)),hRead _ (Ico_subset_Icc_self (hNode j))] at h
    have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a:=0)
      (by simpa only [zero_add] using hNode i) (by simpa only [zero_add] using hNode j)).mp h
    apply Fin.ext
    have hc : (i.val : ℝ) = j.val := (div_left_inj₀ hNr.ne').mp he
    exact_mod_cast hc
  have hEnd (i : Fin N) : γ (node (i.val+1)) = v (finiteBoundaryNext hN i) := by
    unfold finiteBoundaryNext
    split
    · rfl
    · rename_i hi
      have he : i.val+1=N := by have := i.isLt; omega
      rw [he]
      have h1 : node N = 1 := div_self hNr.ne'
      have h0 : node 0 = 0 := by simp [node]
      change γ (node N) = γ (node 0)
      rw [h1,h0,hClosed]
  obtain ⟨hU,hMeet,hHomeo⟩ := hMesh N hm
  refine ⟨hU,hHomeo,?_⟩
  have hP (i j : Fin (m+3)) (hij : i ≠ j) :
      segment ℝ (v i) (v (finiteBoundaryNext hN i)) ∩
        segment ℝ (v j) (v (finiteBoundaryNext hN j)) ⊆ {v i,v (finiteBoundaryNext hN i)} := by
    rw [← hEnd i,← hEnd j]
    exact (hMeet i j hij).le.trans Set.inter_subset_left
  have he : (⋃ i : Fin N, segment ℝ (v i) (v (finiteBoundaryNext hN i))) = C := by
    unfold C
    simp only [← hEnd,v]
  rw [← he]
  exact exists_inside_simplicial_complex_of_finitePolygon (m:=m) v hv hP

end LeanGeometry.Ilmanen1995
