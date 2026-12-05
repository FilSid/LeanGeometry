module

public import LeanGeometry.Ilmanen1995.MaterialSlitVertexGermIncidenceGerms
public import LeanGeometry.Ilmanen1995.MaterialSlitOpenEdgeGermLiftContinuity
public import LeanGeometry.Ilmanen1995.MaterialSlitBankBasisGerms
public import LeanGeometry.Ilmanen1995.MaterialSideLiftContinuity

/-! # Fixed signed edge lifts along genuine internal radial rays -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Filter Function Metric Set Topology

local notation "S¹" => AddCircle (1 : ℝ)
local notation "I" => Icc (0 : ℝ) 1

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Finite ι]
  {U V : Set M} [Finite (ConnectedComponents ↥U)]
  (F : MaterialFaceSlitFamily U) (α : ι → ℝ → M)
  {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
  (hU : IsOpen U) (hOutside : ∀ i, Disjoint (α i '' I) U)
  (f : ConnectedComponents ↥U) (d : F.RefinedSlitIndex (n := n) f)
  {x : M} {m : ℕ} (B : MaterialSlitRadialBankBasis (F.finalFace f) x m)

local notation "Param" => {t : ℝ // t ∈ Ioo 0 B.radius}
local notation "dir" => fun i : Fin m ↦ ((slitRayDirection B.base (B.nodes (Fin.castSucc i) : S¹) : Circle) : ℂ)
local notation "ray" => fun i (t : ℝ) ↦ B.chart (t • dir i)

/-- A single fixed sign of the actual open refined slit lift occupies the
same adjacent center bank over the entire positive radial interval. The
lift tends to the intrinsic center germ of that bank. -/
public theorem exists_fixedSignedLift_on_radial_bank (i j : Fin m)
    (hRay : ∀ t ∈ Ioo 0 B.radius, ray i t ∈ F.refinedSlitOpenEdge α p f d)
    (hAdjacent : i = j ∨ i = finRotate m j) :
    let z (t : Param) := (⟨ray i t.val,hRay t.val t.property⟩ : ↥(F.refinedSlitOpenEdge α p f d))
    let x' : ↥(closure (F.finalFace f)) :=
      ⟨x, (MaterialBankGerm.ofBank B.centeredFamily j).mem_closure_of_isOn
        (MaterialBankGerm.ofBank B.centeredFamily j).isOn_face⟩
    ∃ b : Bool,
      let u (t : Param) := F.refinedSlitOpenEdgeLift α data hU hOutside f d b (z t)
      (∀ t : Param, (u t).side.IsOn (B.bank B.radius j)) ∧
      Tendsto u (comap (Subtype.val : Param → ℝ) (𝓝 (0 : ℝ)))
        (𝓝 (⟨x',MaterialBankGerm.ofBank B.centeredFamily j⟩ : MaterialCutOpen (F.finalFace f))) := by
  intro z x'
  let t₀ : Param := ⟨B.radius/2,half_pos B.radius_pos,half_lt_self B.radius_pos⟩
  obtain ⟨C,_⟩ := F.exists_centered_banks_on_refinedSlitOpenEdge α p f data hU hOutside d (z t₀).property
  obtain ⟨g,hg⟩ := (B.exists_bankGerm_isOn_iff_adjacent_of_ray B.radius_pos le_rfl
    t₀.property i j C).mpr hAdjacent
  obtain ⟨b,hb⟩ := (F.refinedSlitGermEquiv α data hU hOutside f d (z t₀)).surjective g
  let u (t : Param) := F.refinedSlitOpenEdgeLift α data hU hOutside f d b (z t)
  have hZ (t : Param) : t.val • dir i ∈ ball (0 : ℂ) B.radius := by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos t.property.1,Circle.norm_coe,mul_one]
    exact t.property.2
  have hMat : Continuous (fun t : Param ↦ ray i t.val) :=
    B.chart.continuousOn.comp_continuous (continuous_subtype_val.smul continuous_const)
      (fun t ↦ B.source (ball_subset_closedBall (hZ t)))
  have hu : Continuous u := (F.continuous_refinedSlitOpenEdgeLift α data hU hOutside f d b).comp
    (hMat.subtype_mk _)
  let _ : PreconnectedSpace Param := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have h₀ : (u t₀).side.IsOn (B.bank B.radius j) := by
    change (F.refinedSlitGermEquiv α data hU hOutside f d (z t₀) b).IsOn _
    rw [hb]
    exact hg
  have hOn : ∀ t, (u t).side.IsOn (B.bank B.radius j) :=
    MaterialCutOpen.isOn_bank_of_preconnected_lift hu B.centeredFamily.banks j
      (fun t ↦ mem_image_of_mem _ (hZ t)) t₀ h₀
  refine ⟨b,hOn,MaterialCutOpen.tendsto_of_eventually_on_centered_bank x' B.centeredFamily j ?_
    (Eventually.of_forall hOn)⟩
  have hAt : ContinuousAt B.chart (0 : ℂ) :=
    B.chart.continuousAt (B.source (mem_closedBall_self B.radius_pos.le))
  have hCenter : ray i (0 : ℝ) = x := by simp only [zero_smul,B.center]
  have hReal : Tendsto (ray i) (𝓝 (0 : ℝ)) (𝓝 x) := by
    have hLin : ContinuousAt (fun t : ℝ ↦ t • dir i) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have ht : Tendsto (ray i) (𝓝 (0 : ℝ)) (𝓝 (ray i 0)) :=
      hAt.comp_of_eq hLin (zero_smul ℝ _)
    simpa only [hCenter] using ht
  rw [nhds_induced,tendsto_comap_iff]
  exact hReal.comp tendsto_comap

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
