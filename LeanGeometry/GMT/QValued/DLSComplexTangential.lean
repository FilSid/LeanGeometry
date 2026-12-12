module

public import LeanGeometry.GMT.QValued.DLSComplexCircleWhite
public import LeanGeometry.GMT.QValued.DLSVariationCompact
public import LeanGeometry.GMT.QValued.DLSVariationRadialData
import LeanGeometry.GMT.QValued.DLSVariationIntegrable
import LeanGeometry.GMT.QValued.DLSApproxDiffSpeed
import LeanGeometry.GMT.QValued.DLSScalarLocality
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-! # Tangential energy and the approximate differential

The local isometry of White's embedding identifies the norm of a weak
directional derivative simultaneously in every direction, including the
varying tangential field on circles. This identifies the angular energy
with the total minus the normal energy density.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti MeasureTheory Set Metric Filter TopologicalSpace
open scoped Topology ENNReal NNReal
attribute [local instance] matchingMetric

local notation "X" => (Source 2)

variable {m n Q N : ℕ} {Ω : Opens X} {G : Fin 2 → X → Source N}
    {ξ : Sym (Source n) Q → Source N} {f : X → Sym (Source n) Q}
local notation "μΩ" => (volume.restrict (Ω : Set X))

theorem DLSVectorGradient.eq_on_eq {U : Opens (Source m)} {u v : Source m → Source N}
    {B A : Fin m → Source m → Source N} (hb : Bornology.IsBounded (U : Set (Source m)))
    (hB : DLSVectorGradient U 2 u B) (hA : DLSVectorGradient U 2 v A) (j : Fin m) :
    ∀ᵐ x ∂volume.restrict (U : Set (Source m)), u x = v x → B j x = A j x := by
  let L (i : Fin N) : Source N →L[ℝ] ℝ := EuclideanSpace.proj i
  have he (i : Fin N) := dls_partial_eq_on hb (by norm_num : (1:ℝ≥0∞) ≤ 2)
    (hB.1.continuousLinearMap_comp (L i)) (hA.1.continuousLinearMap_comp (L i))
    (fun k => (hB.2 k).1.continuousLinearMap_comp (L i))
    (fun k => (hA.2 k).1.continuousLinearMap_comp (L i))
    (fun k => dls_partial_of_line ((hB.2 k).2.clm_comp (L i)))
    (fun k => dls_partial_of_line ((hA.2 k).2.clm_comp (L i))) j
  filter_upwards [ae_all_iff.mpr he] with x hx huv
  ext i
  exact hx i (congrArg (L i) huv)

theorem dls_plane_jet_speed (hb : Bornology.IsBounded (Ω : Set X))
    (hf : MemMetricSobolev Ω 2 f) (hξ : LipschitzWith 1 ξ)
    (hloc : ∀ a, ∃ δ > (0:ℝ), ∀ t, dist a t < δ → dist (ξ a) (ξ t) = dist a t)
    (hG : DLSVectorGradient Ω 2 (ξ ∘ f) G) :
    ∀ᵐ x ∂μΩ, ∀ a L, HasApproxQFDerivAt f a L x →
      ∀ v, ‖dlsPlaneJet G x v‖^2 = ∑ i, ‖L i v‖^2 := by
  have h : ∀ᵐ x ∂μΩ, ∃ a L, HasApproxQFDerivAt f a L x ∧
      ∀ v, ‖dlsPlaneJet G x v‖^2 = ∑ i, ‖L i v‖^2 := by
    apply hf.ae_of_differentiable_coincidences
    intro g K hg
    have hgm := (memMetricSobolev_of_lipschitz Ω Ω.isOpen hb hg.dist_le_mul 2 hf.1).1
    obtain ⟨b,hb'⟩ := hgm.2.2
    obtain ⟨A,hA⟩ := hb'.vectorGradient hb hf.1 hξ
    have hL := hξ.comp hg
    have hlocal : LocallyLipschitzOn Ω (ξ ∘ g) := fun _ _ => ⟨_,univ,univ_mem,hL.lipschitzOnWith⟩
    have hw := hlocal.hasWeakFDerivOn_fderiv (Ω := Ω) (μ := volume)
    filter_upwards [ae_all_iff.mpr (hG.eq_on_eq hb hA),ae_restrict_of_ae hL.ae_differentiableAt,
      ae_all_iff.mpr fun j => (hA.2 j).2.ae_eq (hw.hasWeakLineDerivOn _)]
      with x hx hd he hfg a L hL' v
    have hcoord (j) : G j x = fderiv ℝ (ξ ∘ g) x (EuclideanSpace.single j 1) :=
      (hx j (congrArg ξ hfg)).trans (he j)
    have hv : v 0 • EuclideanSpace.single (0:Fin 2) (1:ℝ) +
        v 1 • EuclideanSpace.single (1:Fin 2) (1:ℝ) = v := by
      ext j
      fin_cases j <;> simp
    rw [dlsPlaneJet_apply,hcoord,hcoord,← map_smul,← map_smul,← map_add,hv]
    exact hL'.sq_norm_comp hg.continuous.continuousAt (hloc _) hd.hasFDerivAt v
  filter_upwards [h] with x hx a L hd v
  obtain ⟨a',L',hd',he⟩ := hx
  obtain ⟨σ,_,hσ⟩ := hd'.unique hd
  rw [he v,← hσ]
  exact Equiv.sum_comp σ (fun i => ‖L i v‖^2)

theorem dls_unit_frame_energy (M : X →L[ℝ] Source n) (t : ℝ) :
    ‖M (dlsUnitCircle t)‖^2 + ‖M (dlsUnitTangent t)‖^2 =
      ∑ j, ‖M (EuclideanSpace.single j 1)‖^2 := by
  have h₁ : dlsPlane 1 = EuclideanSpace.single 0 1 := by
    simpa only [Complex.coe_orthonormalBasisOneI,Matrix.cons_val_zero] using
      Complex.orthonormalBasisOneI.repr_self 0
  have h₂ : dlsPlane Complex.I = EuclideanSpace.single 1 1 := by
    simpa only [Complex.coe_orthonormalBasisOneI,Matrix.cons_val_one,Matrix.cons_val_zero] using
      Complex.orthonormalBasisOneI.repr_self 1
  rw [Fin.sum_univ_two,← h₁,← h₂]
  have he := dlsPlaneDensity_mul (M.comp dlsPlane.toContinuousLinearEquiv.toContinuousLinearMap)
    (dlsPhase t)
  rw [dlsPhase_norm,one_pow,one_mul] at he
  exact he

theorem dls_tangential_energy (M : Fin Q → X →L[ℝ] Source n)
    (c : X) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (∑ i, ‖M i (r • dlsUnitTangent t)‖^2) =
      r^2 * (dlsSheetEnergy M - dlsNormalEnergy c (dlsCirclePoint c r t) M) := by
  have he : dlsRadialUnit c (dlsCirclePoint c r t) = dlsUnitCircle t := by
    rw [dlsRadialUnit,dlsCirclePoint,add_sub_cancel_left,norm_smul,dlsUnitCircle_norm,
      Real.norm_eq_abs,abs_of_pos hr,mul_one,inv_smul_smul₀ hr.ne']
  rw [dlsNormalEnergy,he,dlsSheetEnergy,Finset.sum_comm (s := Finset.univ (α:=Fin 2)),
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow,← dls_unit_frame_energy (M i) t,
    add_sub_cancel_left]

end LeanGeometry.QValued
