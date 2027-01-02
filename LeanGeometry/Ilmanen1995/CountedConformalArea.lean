module

public import LeanGeometry.Ilmanen1995.RadialMaterialArea
import LeanGeometry.Ilmanen1995.GulliverRemovablePuncture
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # Counted area in a conformal coordinate

Use the operator norm squared as the area element in a complex chart.
Change of coordinates to the product plane preserves Lebesgue measure.
Coincident material points are counted by the finite fibres.
-/

namespace LeanGeometry.Ilmanen1995

open Set Function MeasureTheory Filter Topology
open scoped ENNReal Matrix InnerProductSpace
open LeanGeometry.Huisken1990 (surfaceDensity)

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)
local notation "eC" => Complex.equivRealProdCLM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : ℂ → E} {S : Set ℂ}

private theorem density_complex_conformal {z : ℂ} {H : Plane → E}
    (hd : fderiv ℝ H (eC z) = (fderiv ℝ G z).comp (eC).symm.toContinuousLinearMap)
    (hn : ‖fderiv ℝ G z 1‖ = ‖fderiv ℝ G z Complex.I‖)
    (ho : ⟪fderiv ℝ G z 1, fderiv ℝ G z Complex.I⟫_ℝ = 0) :
    surfaceDensity H frame (eC z) = ‖fderiv ℝ G z‖^2 := by
  have h0 : (eC).symm (1,0) = 1 := by apply (eC).symm_apply_eq.mpr; simp
  have h1 : (eC).symm (0,1) = Complex.I := by apply (eC).symm_apply_eq.mpr; simp
  have ho' := (real_inner_comm (fderiv ℝ G z 1) (fderiv ℝ G z Complex.I)).trans ho
  rw [norm_clm_eq_norm_one_of_conformal hn ho]
  simp only [surfaceDensity,hd,Matrix.det_fin_two,Matrix.gram_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    Matrix.cons_val_zero,Matrix.cons_val_one,h0,h1,ho,ho',real_inner_self_eq_norm_sq,← hn]
  rw [zero_mul,sub_zero,← sq,Real.sqrt_sq (sq_nonneg _)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Area of an open immersed conformal chart, allowing overlap of its
images. The domain may omit the centre point. -/
public theorem counted_complex_conformal_area (hS : IsOpen S)
    (hG : ContDiffOn ℝ 1 G S)
    (hi : ∀ z ∈ S, Injective (fderiv ℝ G z))
    (hn : ∀ z ∈ S, ‖fderiv ℝ G z 1‖ = ‖fderiv ℝ G z Complex.I‖)
    (ho : ∀ z ∈ S, ⟪fderiv ℝ G z 1, fderiv ℝ G z Complex.I⟫_ℝ = 0)
    (hf : ∀ y, (S ∩ G ⁻¹' {y}).Finite) :
    ((μHE[2] : Measure E).withDensity (fun y ↦ (Nat.card ↥(S ∩ G ⁻¹' {y}) : ℝ≥0∞))) univ =
      ∫⁻ z in S, ENNReal.ofReal (‖fderiv ℝ G z‖^2) := by
  classical
  rcases S.eq_empty_or_nonempty with h|⟨z₀,hz₀⟩
  · simp [h]
  let T := eC '' S
  have hT : IsOpen T := (eC).toHomeomorph.isOpenMap _ hS
  let g : Plane → S := fun p ↦ if h : (eC).symm p ∈ S then ⟨_,h⟩ else ⟨z₀,hz₀⟩
  have hgp (p : Plane) (hp : p ∈ T) : (g p).val = (eC).symm p := by
    have h : (eC).symm p ∈ S := by
      obtain ⟨z,hz,rfl⟩ := hp
      rwa [(eC).symm_apply_apply]
    simp [g,h]
  have hg : BijOn g T univ := by
    refine ⟨mapsTo_univ _ _,fun p hp q hq he ↦ (eC).symm.injective ?_,?_⟩
    · rw [← hgp p hp,← hgp q hq,he]
    · intro z _
      have hz : eC z.val ∈ T := mem_image_of_mem _ z.property
      exact ⟨_,hz,Subtype.ext ((hgp _ hz).trans ((eC).symm_apply_apply _))⟩
  let F : S → E := G ∘ Subtype.val
  have hfin (y : E) : (F ⁻¹' {y}).Finite := by
    apply ((hf y).preimage (Subtype.val_injective (p := (· ∈ S))).injOn).subset
    exact fun z hz ↦ ⟨z.property,hz⟩
  have hcard (y : E) : Nat.card ↥(S ∩ G ⁻¹' {y}) = Nat.card ↥(F ⁻¹' {y}) := by
    have hb : BijOn (Subtype.val : S → ℂ) (F ⁻¹' {y}) (S ∩ G ⁻¹' {y}) :=
      ⟨fun z hz ↦ ⟨z.2,hz⟩,Subtype.val_injective.injOn,
        fun z hz ↦ ⟨⟨z,hz.1⟩,hz.2,rfl⟩⟩
    exact (Nat.card_congr (hb.equiv _)).symm
  have hc : EqOn (G ∘ (eC).symm) (F ∘ g) T := fun p hp ↦ congrArg G (hgp p hp).symm
  have hc' : ContDiffOn ℝ 1 (F ∘ g) T := by
    refine (hG.comp (eC).symm.contDiff.contDiffOn ?_).congr hc.symm
    exact fun p hp ↦ (hgp p hp) ▸ (g p).property
  have hd (z : ℂ) (hz : z ∈ S) :
      fderiv ℝ (F ∘ g) (eC z) = (fderiv ℝ G z).comp (eC).symm.toContinuousLinearMap := by
    have hdG : HasFDerivAt G (fderiv ℝ G z) ((eC).symm (eC z)) := by
      rw [(eC).symm_apply_apply]
      exact ((hG.contDiffAt (hS.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
    exact ((hdG.comp _ (eC).symm.toContinuousLinearMap.hasFDerivAt).congr_of_eventuallyEq
      (hc.symm.eventuallyEq_of_mem (hT.mem_nhds (mem_image_of_mem _ hz)))).fderiv
  have hi' : ∀ p ∈ T, Injective (fderiv ℝ (F ∘ g) p) := by
    rintro _ ⟨z,hz,rfl⟩
    rw [hd _ hz]
    exact (hi z hz).comp (eC).symm.injective
  simp_rw [hcard]
  rw [counted_hausdorff_area_eq_gram_integral hT hT.measurableSet
    (Subset.refl _) hg hfin hc' hi']
  have hmp : MeasurePreserving eC := Complex.volume_preserving_equiv_real_prod
  have he := (eC).toHomeomorph.measurableEmbedding
  refine ((hmp.restrict_image_emb he S).lintegral_comp_emb he
    (coareaAreaDensity (F ∘ g) T)).symm.trans ?_
  apply setLIntegral_congr_fun hS.measurableSet
  intro z hz
  change coareaAreaDensity (F ∘ g) T (eC z) = ENNReal.ofReal (‖fderiv ℝ G z‖^2)
  rw [coareaAreaDensity,indicator_of_mem (show eC z ∈ T from mem_image_of_mem _ hz),
    density_complex_conformal (hd z hz) (hn z hz) (ho z hz)]

end LeanGeometry.Ilmanen1995
