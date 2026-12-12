module

public import LeanGeometry.GMT.QValued.DLSMinCompactBlend
import LeanGeometry.GMT.QValued.DLSVariationCompact
import LeanGeometry.GMT.QValued.DLSJoin
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! # Comparison across a compactly supported transition

Inside the smaller set the competitor is the comparison map. Outside the
larger set it is the minimizer. The derivative of the cutoff only enters
the coefficient of the squared distance on the transition region.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace Bornology
open scoped Topology ENNReal NNReal
attribute [local instance] matchingMetric

variable {m n Q : ℕ}
local notation "X" => Source m
local notation "Z" => Sym (Source n) Q
variable {Ω U : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
    {u : ℕ → Source m → Sym (Source n) Q}
    {b c : Fin m → Source m → ℝ} {A : Set (Source m)}
local notation "μΩ" => volume.restrict (Ω : Set X)
variable {V : Opens (Source m)}

/-- On a measurable coincidence set the energy densities agree a.e.,
including when that set need not be open. -/
theorem IsLeastSobolevBound.energy_eqOn (hb : IsBounded (Ω : Set X))
    (hf : IsLeastSobolevBound Ω 2 f b) (hg : IsLeastSobolevBound Ω 2 g c)
    (hA : MeasurableSet A) (hs : A ⊆ (Ω : Set X)) (he : EqOn f g A) :
    dlsEnergyOn b A = dlsEnergyOn c A := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hA,ae_restrict_of_ae_restrict_of_subset hs
    (IsLeastSobolevBound.sq_sum_eq_on_eq hb hf hg)] with x hx hx' using hx' (he hx)

private theorem compare_on_inner {w : X → Z} {a : Fin m → X → ℝ}
    (hb : IsBounded (Ω : Set X)) (hm : IsDirMinimizing Ω f)
    (hf : IsLeastSobolevBound Ω 2 f b) (hg : IsLeastSobolevBound Ω 2 g c)
    (hw : IsLeastSobolevBound Ω 2 w a) (hu : U ≤ V)
    (hk : IsCompact (closure (V : Set X))) (hs : closure (V : Set X) ⊆ (Ω : Set X))
    (hin : EqOn w g U) (hout : ∀ x ∉ (V : Set X), w x = f x) :
    dlsEnergyOn b U ≤ dlsEnergyOn c U + dlsEnergyOn a ((V : Set X) \ U) := by
  have hv := (subset_closure (s:=(V : Set X))).trans hs
  have hU := SetLike.coe_subset_coe.mpr hu
  have hF := hf.energy_subdomain hb le_rfl
  have hW := hw.energy_subdomain hb le_rfl
  have ht := SameSobolevTrace.of_eq_off_compact hW.1 hF.1 hk hs
    (.of_forall fun x hx => hout x fun h => hx (subset_closure h))
  obtain ⟨D,hD,hbest⟩ := hm
  have hle := (hF.unique hD).trans_le (hbest _ _ hW ht)
  have he := hw.energy_eqOn hb hf (Ω.isOpen.measurableSet.diff V.isOpen.measurableSet)
    sdiff_subset (fun x hx => hout x hx.2)
  rw [hw.1.energy_sdiff V.isOpen.measurableSet hv Subset.rfl,
    hf.1.energy_sdiff V.isOpen.measurableSet hv Subset.rfl] at he
  rw [hw.1.energy_sdiff U.isOpen.measurableSet hU hv,
    hw.energy_eqOn hb hg U.isOpen.measurableSet (hU.trans hv) hin]
  have hn := dlsEnergyOn_nonneg b ((V : Set X) \ U)
  rw [hf.1.energy_sdiff U.isOpen.measurableSet hU hv] at hn
  linarith

/-- A shell can be chosen before specifying the two maps. The constant
multiplying the two shell energies is independent of the choice of shell. -/
theorem dls_minimizer_shell [NeZero n] [NeZero Q] (hΩ : IsBounded (Ω : Set X)) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : Opens X,
      IsCompact (closure (U : Set X)) → closure (U : Set X) ⊆ (Ω : Set X) →
      ∃ (V : Opens X) (L : ℝ), 0 ≤ L ∧ U ≤ V ∧ IsCompact (closure (V : Set X)) ∧
        closure (V : Set X) ⊆ (Ω : Set X) ∧
        ∀ {f g : X → Z} {b c : Fin m → X → ℝ},
        IsDirMinimizing Ω f → IsLeastSobolevBound Ω 2 f b → IsLeastSobolevBound Ω 2 g c →
        dlsEnergyOn b U ≤ dlsEnergyOn c U +
          C * (dlsEnergyOn b ((V : Set X) \ U) + dlsEnergyOn c ((V : Set X) \ U)) +
          L * (∫ x in (V : Set X) \ U, matchingDist (g x) (f x)^2) := by
  obtain ⟨N,K,ξ,ρ,hξ,hK,hi⟩ := dls_lipschitz_inverse Q n
  refine ⟨3 * (K:ℝ)^2 + 1,by positivity,?_⟩
  intro U hk hs
  obtain ⟨η,M,hη,hr,hone,hc,ht,_,_,hd⟩ := hk.exists_contDiff_cutoff_with_bounds Ω.isOpen hs
  let V : Opens X := ⟨Function.support η,hη.continuous.isOpen_support⟩
  have he (x) (hx : x ∈ U) : η x = 1 :=
    show x ∈ η ⁻¹' {1} from interior_subset (hone (subset_closure hx))
  have hu : U ≤ V := fun x hx => show η x ≠ 0 from (he x hx).symm ▸ one_ne_zero
  have hv : closure (V : Set X) ⊆ (Ω : Set X) := ht
  have hD (x : X) : ‖fderiv ℝ η x‖ ≤ M := by
    simpa only [_root_.gradient,LinearIsometryEquiv.norm_map] using hd x
  refine ⟨V,3 * (K:ℝ)^2 * m * M^2,by positivity,hu,hc,hv,?_⟩
  intro f g b c hm hf hg
  obtain ⟨w,a,hw,hin,hout,hbound⟩ :=
    dls_compact_blend hξ hK hi hΩ hg.1 hf.1 hη (fun x => hr (mem_range_self x)) hD
  have h := compare_on_inner hΩ hm hf hg hw hu hc hv (fun x hx => hin x (he x hx))
    (fun x hx => hout x (Function.notMem_support.mp hx))
  let S := (V : Set X) \ U
  have hS : S ⊆ (Ω : Set X) := sdiff_subset.trans (subset_closure.trans hv)
  linarith only [h,hbound S hS,dlsEnergyOn_nonneg b S,dlsEnergyOn_nonneg c S]

end LeanGeometry.QValued
