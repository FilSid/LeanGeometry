module

public import LeanGeometry.Ilmanen1995.MaterialAtlasVertexAngles
public import LeanGeometry.Ilmanen1995.UnorientedVertexFans
import LeanGeometry.Ilmanen1995.RegularProductCharts
import Mathlib.Tactic.FinCases

/-! # Orientation-independent tangent fans for a material immersion atlas -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function InnerProductGeometry Set
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle
local notation "R" => referenceTriangleCorner
local notation "std" => Module.Basis.finTwoProd ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E T VI VB : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype T]

private theorem corner_mem_standard_triangle (k : Fin 3) : R k ∈ Δ := by
  fin_cases k <;> norm_num [referenceTriangleCorner, standardCoordinateTriangle]

omit [T2Space M] in
private theorem materialAtlas_fderiv_injective (S : ProperImmersedSurfaceSlice M E)
    (i : ℕ) {z : Plane} (hz : z ∈ (S.charts i).target) :
    Injective (fderiv ℝ (S.position ∘ S.inverse i) z) := by
  have hStd : (⇑std : Fin 2 → Plane) = frame := by
    funext j
    fin_cases j <;> simp
  have hL := S.frameIndependent i z hz
  rw [← hStd] at hL
  exact LinearMap.injective_of_linearIndependent
    (f := (fderiv ℝ (S.position ∘ S.inverse i) z).toLinearMap) (by rw [(std).span_eq]) hL

set_option maxHeartbeats 650000 in
/-- Actual corners of differently charted material faces contribute
their ambient induced angles to one common material tangent fan. The sums are `2π`
in the interior and `π` at a regular boundary point. The face and vertex
charts can be independently oriented. -/
public theorem vertexAngleSums_of_unoriented_material_atlas_neighborhoods
    (S : ProperImmersedSurfaceSlice M E) (idx : T → ℕ) (q : T → Plane → Plane)
    (hq : ∀ i, ContDiff ℝ 2 (q i)) (hInj : ∀ i, InjOn (q i) Δ)
    (hRank : ∀ i z, z ∈ Δ → Injective (fderiv ℝ (q i) z))
    (hMap : ∀ i, MapsTo (q i) Δ (S.charts (idx i)).target)
    (hDisj : Pairwise (Disjoint on fun i ↦ (S.inverse (idx i) ∘ q i) '' interior Δ))
    (vertex : T × Fin 3 → VI ⊕ VB)
    (d : MaterialAtlasVertexNeighborhoods S.charts (fun i ↦ S.inverse (idx i) ∘ q i) vertex) :
    let γ (c : T × Fin 3) := (S.position ∘ S.inverse (idx c.1)) ∘ (q c.1 ∘ coordinateTriangleEdge c.2)
    let angles (c : T × Fin 3) := angle (-(deriv (γ c) 1)) (deriv (γ (c.1,c.2+1)) 0)
    (∀ v : VI, vertexAngleSum vertex angles (.inl v) = 2 * Real.pi) ∧
    (∀ v : VB, vertexAngleSum vertex angles (.inr v) = Real.pi) := by
  classical
  intro γ angles
  let face (i : T) := S.inverse (idx i) ∘ q i
  have hC (i : T) : ContinuousOn (face i) Δ :=
    (((S.charts (idx i)).symm.continuousOn).congr (S.inverse_eq (idx i))).comp
      (hq i).continuous.continuousOn (hMap i)
  have hI (i : T) : InjOn (face i) Δ := by
    intro z hz w hw he
    have hzT := hMap i hz
    have hwT := hMap i hw
    change S.inverse (idx i) (q i z) = S.inverse (idx i) (q i w) at he
    rw [S.inverse_eq _ hzT, S.inverse_eq _ hwT] at he
    exact hInj i hz hw ((S.charts _).symm.injOn hzT hwT he)
  have hCAt (i : T) (k : Fin 3) : ContinuousAt (face i) (R k) :=
    (((S.charts (idx i)).symm.continuousOn.congr (S.inverse_eq (idx i))).continuousAt
      ((S.charts (idx i)).open_target.mem_nhds (hMap i (corner_mem_standard_triangle k)))).comp
      ((hq i).continuous.continuousAt)
  have hAt (v : VI ⊕ VB) (i : T) (k : Fin 3) (hk : face i (R k) = d.position v) :
      ContDiffAt ℝ 1 ((S.charts (d.chart v)) ∘ face i) (R k) ∧
      Injective (fderiv ℝ ((S.charts (d.chart v)) ∘ face i) (R k)) := by
    let i₀ := idx i
    let j := d.chart v
    let τ := (S.charts i₀).symm.trans (S.charts j)
    let z := q i (R k)
    have hCorner := corner_mem_standard_triangle k
    have hz : z ∈ (S.charts i₀).target := hMap i hCorner
    have hOverlap : face i (R k) ∈ (S.charts j).source := hk.symm ▸ d.mem_source v
    have hJet := S.material_face_fderiv_in_chart i₀ j
      ((hq i).contDiffAt.of_le (by decide)) hz hOverlap
    have hzτ : z ∈ τ.source := by
      refine ⟨hz, ?_⟩
      change (S.charts i₀).symm z ∈ (S.charts j).source
      rwa [← S.inverse_eq i₀ hz]
    have hτ : DifferentiableAt ℝ τ z :=
      (((S.transitions i₀ j).of_le (by decide : (1 : ℕ∞ω) ≤ 2)).contDiffAt
        (τ.open_source.mem_nhds hzτ)).differentiableAt_one
    have hτInv : DifferentiableAt ℝ τ.symm (τ z) :=
      (((S.transitions j i₀).of_le (by decide : (1 : ℕ∞ω) ≤ 2)).contDiffAt
        (τ.open_target.mem_nhds (τ.map_source hzτ))).differentiableAt_one
    have hτInj := (bijective_fderiv_symm_of_differentiableAt τ.symm hzτ hτInv hτ).injective
    refine ⟨hJet.1, ?_⟩
    rw [hJet.2]
    exact hτInj.comp (hRank i _ hCorner)
  have hSum (v : VI ⊕ VB) (ℓ : Plane →L[ℝ] ℝ)
      (hLocal :
        let a := S.charts (d.chart v)
        let x := a (d.position v)
        (∀ᶠ w in 𝓝 x, (a.symm w ∈ ⋃ i, face i '' Δ) ↔ 0 ≤ ℓ (w-x)) ∨
        ∃ g : Plane → ℝ, HasFDerivAt g ℓ x ∧ g x = 0 ∧ ℓ ≠ 0 ∧
          ∀ᶠ w in 𝓝 x, (a.symm w ∈ ⋃ i, face i '' Δ) ↔ 0 ≤ g w) :
      vertexAngleSum vertex angles v = if ℓ = 0 then 2 * Real.pi else Real.pi := by
    let a := S.charts (d.chart v)
    let p := d.position v
    have hp := d.mem_source v
    have hx : a p ∈ a.target := a.map_source hp
    have hEq : S.position ∘ a.symm =ᶠ[𝓝 (a p)] S.position ∘ S.inverse (d.chart v) :=
      (a.open_target.eventually_mem hx).mono fun _ hw ↦ congrArg S.position ((S.inverse_eq _ hw).symm)
    have hX : ContDiffAt ℝ 1 (S.position ∘ a.symm) (a p) :=
      (((S.smooth _).of_le (by decide)).contDiffAt (a.open_target.mem_nhds hx)).congr_of_eventuallyEq hEq
    have hImm : Injective (fderiv ℝ (S.position ∘ a.symm) (a p)) := by
      rw [hEq.fderiv_eq]
      exact S.materialAtlas_fderiv_injective _ hx
    have hLabels (i : T) (j : Fin 3) : face i (R (j+1)) = p ↔ vertex (i,j) = v := by
      have hLabel : face i (R (j+1)) = d.position (vertex (i,j)) := d.position_corner (i,j)
      rw [hLabel]
      exact d.injective_position.eq_iff
    exact vertexAngleSum_of_unoriented_materialChart_local_cover S.position face vertex v p a hp hC hI
      (d.incident_corner v) hDisj (hAt v)
      (fun i k _ ↦ hCAt i k) hLabels hX hImm ℓ hLocal
  constructor
  · intro v
    have hs := hSum (.inl v) 0 (Or.inl (by
      filter_upwards [d.interior_nhds v] with w hw
      exact iff_of_true hw (by simp only [zero_apply, le_refl])))
    simpa using hs
  · intro v
    obtain ⟨g,ℓ,hDer,hZero,hNe,hNear⟩ := d.boundary_nhds v
    have hs := hSum (.inr v) ℓ (Or.inr ⟨g,hDer,hZero,hNe,hNear⟩)
    simpa only [ite_eq_right hNe] using hs

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
