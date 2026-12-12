module

public import LeanGeometry.GMT.QValued.DLSComplexIsometry
public import LeanGeometry.GMT.QValued.DLSComplexOrbit
import LeanGeometry.GMT.QValued.DLSWhiteEmbedding

/-! # The interior energy identity of De Lellis–Spadaro Lemma 3.12

The proof lifts to the ordered orbit on the disk, takes White coordinates,
then descends its weak differential. The test-function argument holds on
the entire disk, so neither a cut nor the branch point is removed from
the final Sobolev domain. The energy on the target side is the intrinsic
least weak distance-probe energy of Definition 0.6.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric TauCeti TopologicalSpace Bornology
open scoped NNReal
attribute [local instance] matchingMetric

local notation "𝔻" => (ball (0:ℂ) 1)
local notation "𝔹" => (ball (0:Source 2) 1)

variable {n N Q : ℕ}

private theorem disk_postcompose {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {u : ℂ → E} {D : ℂ → ℂ →L[ℝ] E}
    (hu : DLSBallGradient u D) {φ : E → Source N} (hφ : LipschitzWith 1 φ)
    (hloc : ∀ a, ∃ δ > (0:ℝ), ∀ t, dist a t < δ → dist (φ a) (φ t) = dist a t) :
    ∃ H, DLSBallGradient (φ ∘ u) H ∧
      (∫ z in 𝔻, dlsPlaneDensity (H z)) = ∫ z in 𝔻, dlsPlaneDensity (D z) := by
  let e := (stdOrthonormalBasis ℝ E).repr
  let L := e.toContinuousLinearEquiv.toContinuousLinearMap
  have h := hu.clm L
  obtain ⟨G,hG,hGE⟩ := h.to_vector
  have hφ' : LipschitzWith 1 (φ ∘ e.symm) := by
    simpa only [one_mul] using hφ.comp e.symm.isometry.lipschitzWith
  have hloc' (a) : ∃ δ > (0:ℝ), ∀ t, dist a t < δ →
      dist ((φ ∘ e.symm) a) ((φ ∘ e.symm) t) = dist a t := by
    obtain ⟨δ,hδ,hd⟩ := hloc (e.symm a)
    exact ⟨δ,hδ,fun t ht => (hd _ ((e.symm.isometry.dist_eq a t).trans_lt ht)).trans
      (e.symm.isometry.dist_eq a t)⟩
  obtain ⟨G',hG',hcmp⟩ := hG.pointed_isometry isBounded_ball hφ' hloc'
  obtain ⟨H,hH,hHE⟩ := hG'.to_disk
  have he : ((φ ∘ e.symm) ∘ ((L ∘ u) ∘ dlsPlane.symm)) ∘ dlsPlane = φ ∘ u := by
    funext z
    simp only [Function.comp_apply,dlsPlane.symm_apply_apply]
    exact congrArg φ (e.symm_apply_apply _)
  rw [he] at hH
  refine ⟨H,hH,hHE.trans ?_⟩
  have hnorm (x : E) : ‖L x‖ = ‖x‖ := e.norm_map x
  simp only [dlsPlaneDensity,ContinuousLinearMap.comp_apply,hnorm] at hGE
  refine Eq.trans (integral_congr_ae ?_) hGE
  filter_upwards [ae_all_iff.mpr hcmp] with x hx
  exact Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (hx j)

private theorem forget_postcompose
    {u : ℂ → PiLp 2 (fun _ : Fin Q => Source n)}
    {D : ℂ → ℂ →L[ℝ] PiLp 2 (fun _ : Fin Q => Source n)}
    (hu : DLSBallGradient u D)
    {ξ : Sym (Source n) Q → Source N} (hξ : LipschitzWith 1 ξ)
    (hloc : ∀ a, ∃ δ > (0:ℝ), ∀ t, dist a t < δ → dist (ξ a) (ξ t) = dist a t) :
    ∃ H, DLSBallGradient ((ξ ∘ forgetLabels) ∘ u) H ∧
      (∫ z in 𝔻, dlsPlaneDensity (H z)) = ∫ z in 𝔻, dlsPlaneDensity (D z) := by
  apply disk_postcompose hu (by simpa only [one_mul] using hξ.comp forgetLabels_lipschitz)
  intro a
  obtain ⟨r,hr,he⟩ := forgetLabels_pointed_isometry a
  obtain ⟨s,hs,hf⟩ := hloc (forgetLabels a)
  refine ⟨min r s,lt_min hr hs,fun t ht => ?_⟩
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp ht
  exact (hf _ ((he t ht₁).trans_lt ht₂)).trans (he t ht₁)

private theorem white_to_intrinsic
    {f : ℂ → Sym (Source n) Q} {ξ : Sym (Source n) Q → Source N}
    (hξ : LipschitzWith 1 ξ) (hi : Function.Injective ξ)
    {C : ℝ≥0} (hinv : ∀ a b, dist a b ≤ C * dist (ξ a) (ξ b))
    (hloc : ∀ a, ∃ δ > (0:ℝ), ∀ t, dist a t < δ → dist (ξ a) (ξ t) = dist a t)
    {D : ℂ → ℂ →L[ℝ] Source N} (hD : DLSBallGradient (ξ ∘ f) D) :
    HasDirichletEnergy 𝔹 (f ∘ dlsPlane.symm) (∫ z in 𝔻, dlsPlaneDensity (D z)) := by
  obtain ⟨G,hG,hGE⟩ := hD.to_vector
  have hf : MemMetricSobolev (dlsUnitBall (Source 2)) 2 (f ∘ dlsPlane.symm) :=
    (dls_sobolev_iff_vectorGradient (Ω := dlsUnitBall (Source 2)) isBounded_ball
      (by norm_num) hξ hinv).mpr ⟨G,hG⟩
  obtain ⟨_,H,_,hH,_,hHE⟩ := dls_proposition_2_20 (Ω := dlsUnitBall (Source 2))
    isBounded_ball hi hξ hloc hf
  have he : (∫ x in 𝔹, ∑ j, ‖H j x‖^2) = ∫ x in 𝔹, ∑ j, ‖G j x‖^2 := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr (hH.ae_eq hG)] with x hx
    exact Finset.sum_congr rfl fun i _ => congrArg (fun v => ‖v‖^2) (hx i)
  rw [← hGE,← he]
  exact hHE


/-- DLS Lemma 3.12, interior assertion and equation (3.24).
The single-valued hypothesis is a square-integrable weak gradient.
The output includes intrinsic Sobolev membership of the entire disk. -/
theorem dls_lemma_3_12_interior [NeZero n] (hQ : 0 < Q)
    {ζ : ℂ → Source n} {A : ℂ → ℂ →L[ℝ] Source n} (hζ : DLSBallGradient ζ A) :
    HasDirichletEnergy 𝔹 (rollDisk Q ζ ∘ dlsPlane.symm)
      (∫ z in 𝔻, dlsPlaneDensity (A z)) := by
  let : NeZero Q := ⟨hQ.ne'⟩
  obtain ⟨N,C,hC,ξ,hi,hξ,hinv,hloc⟩ := white_bilipschitz_embedding Q n
  obtain ⟨D,hD,hDE⟩ := hζ.root_orbit Q
  obtain ⟨H,hH,hHE⟩ := forget_postcompose hD hξ hloc
  have he : (ξ ∘ forgetLabels) ∘ (fun z =>
      WithLp.toLp 2 (fun i : Fin Q => ζ (dlsRootRotation i z))) =
      fun z : ℂ => (ξ ∘ rollDisk Q ζ) (z^Q) := by
    funext z
    exact congrArg ξ (Sym.ext (rollDisk_labels ζ z))
  rw [he] at hH
  let i : Fin Q := ⟨0,hQ⟩
  have h := white_to_intrinsic (f := rollDisk Q ζ) hξ hi (C := ⟨C,hC.le⟩) hinv hloc
    (hH.descend i)
  have he' := (hH.descend_energy i).symm.trans (hHE.trans hDE)
  rw [← mul_left_cancel₀ (show (Q:ℝ) ≠ 0 by exact_mod_cast hQ.ne') he']
  exact h

/-- The same statement directly from the two weak columns on the standard
Euclidean unit disk of the repository. -/
theorem dls_lemma_3_12_columns [NeZero n] (hQ : 0 < Q)
    {ζ : Source 2 → Source n} {G : Fin 2 → Source 2 → Source n}
    (hζ : DLSVectorGradient (dlsUnitBall (Source 2)) 2 ζ G) :
    HasDirichletEnergy 𝔹 (rollDisk Q (ζ ∘ dlsPlane) ∘ dlsPlane.symm)
      (∫ x in 𝔹, ∑ j, ‖G j x‖^2) := by
  obtain ⟨A,hA,he⟩ := hζ.to_disk
  rw [← he]
  exact dls_lemma_3_12_interior hQ hA

end LeanGeometry.QValued
