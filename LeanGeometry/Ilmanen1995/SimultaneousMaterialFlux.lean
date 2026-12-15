module

public import LeanGeometry.Ilmanen1995.OpenMaterialVariation
public import LeanGeometry.Ilmanen1995.RegularBallFluxIdentity
public import LeanGeometry.Ilmanen1995.CountableMaterialPatches
import all LeanGeometry.Ilmanen1995.RegularBallFluxIdentity
import all LeanGeometry.Ilmanen1995.MaterialSphereFlux
import all LeanGeometry.Ilmanen1995.RadialTestDivergence
import all LeanGeometry.Ilmanen1995.RadialVariationTests
import all LeanGeometry.Ilmanen1995.ExteriorShellCoarea
import all LeanGeometry.Ilmanen1995.CountableMaterialPatches
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Local radial flux simultaneously on all compact splits of a cut -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace ENNReal Manifold unitInterval

local notation "Plane" => ℝ × ℝ
local notation "std" => Module.Basis.finTwoProd ℝ
local notation "J°" => Ioo (0 : ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  {S : ProperImmersedSurfaceSlice M E} {y : E} (K : S.RadialCoareaKernel y 1)
  [BorelSpace M]

local notation "J" => Ioo (1 : ℝ) 2
local notation "rad" => fun x : M ↦ ‖S.position x-y‖
local notation "shell" => (rad) ⁻¹' J
local notation "outer" => S.position ⁻¹' Metric.closedBall y 2

variable [T2Space M]
local notation "work" => radialWork S y
local notation "density" => S.secondFundamentalSq
local notation "κ" => S.radialCurvatureMajorant y K.gradient
local notation "energy" => ∫ x in (outer), density x ∂S.area
variable {r : ℝ}
local notation "cut" => S.position ⁻¹' Metric.closedBall y r
local notation "sph" => S.position ⁻¹' Metric.sphere y r
local notation "partEnergy" => ∫ x in (cut), density x ∂S.area

local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
variable [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace E] [BorelSpace E]

private theorem local_radial_test {U : Set M} (hU : IsOpen U)
    {T : ℝ} (hT : T < 2) (hc : IsCompact (U ∩ S.position ⁻¹' Metric.closedBall y T))
    {w : ℝ → ℝ} (hw : Continuous w) (hs : HasCompactSupport w)
    (hT' : tsupport w ⊆ Ioo 1 T) :
    (∫ r in J, w r * ballFluxFor S y (S.area.restrict U) r) =
      ∫ r in J, w r * sphereFluxOn K U r := by
  let := S.area_compact_finite
  have hJ := hT'.trans (Ioo_subset_Ioo_right hT.le)
  let Y (z : E) := testTail w ‖z-y‖ • (z-y)
  have hY : ContDiff ℝ 1 Y :=
    (radial_test_contDiff hw hs hJ y).smul (contDiff_id.sub contDiff_const)
  have hz {x : E} (hx : x ∉ Metric.closedBall y T) : Y x = 0 := by
    have h : T < ‖x-y‖ := by simpa [Metric.mem_closedBall,dist_eq_norm] using hx
    have he : testTail w ‖x-y‖ = 0 := by
      unfold testTail
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro u hu
      exact notMem_support.mp fun h' ↦ (h.trans_le hu.1).not_ge (hT' (subset_tsupport w h')).2.le
    exact (congrArg (fun t : ℝ ↦ t • (x-y)) he).trans (zero_smul ℝ _)
  have hsub : tsupport Y ⊆ Metric.closedBall y T :=
    closure_minimal (fun x hx ↦ by_contra fun hn ↦ hx (hz hn)) Metric.isClosed_closedBall
  have hk : IsCompact (U ∩ S.position ⁻¹' tsupport Y) := by
    rw [show U ∩ S.position ⁻¹' tsupport Y =
        (U ∩ S.position ⁻¹' Metric.closedBall y T) ∩ S.position ⁻¹' tsupport Y by
      rw [inter_assoc,inter_eq_self_of_subset_right (preimage_mono hsub)]]
    exact hc.inter_right ((isClosed_tsupport _).preimage S.proper.continuous)
  have h₀ := firstVariation_on_open hU hY hk
  let f (x : M) := testTail w ((rad) x) * radialWork S y x
  let g (x : M) := w ((rad) x) * ((rad) x * ‖K.gradient x‖^2)
  let D (x : M) := surfaceVarifoldDivergence Y (S.position x,S.tangentPlane x)
  let H (x : M) := ⟪S.meanCurvature x,Y (S.position x)⟫_ℝ
  have hZ := S.proper.isCompact_preimage (isCompact_closedBall y 2)
  have hD : IntegrableOn D U S.area := by
    apply Integrable.integrableOn
    have hd : Continuous D := (continuous_surfaceVarifoldDivergence hY).comp
      (S.proper.continuous.prodMk S.continuous_tangentPlane)
    apply hd.integrable_of_hasCompactSupport
    apply hZ.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hZ.isClosed
    intro x hx
    exact Metric.closedBall_subset_closedBall hT.le (hsub (by_contra fun h ↦
      hx (surfaceVarifoldDivergence_eq_zero_of_notMem_tsupport h)))
  have hH : IntegrableOn H U S.area := by
    apply Integrable.integrableOn
    have hh : Continuous H := S.continuous_meanCurvature.inner (hY.continuous.comp S.proper.continuous)
    apply hh.integrable_of_hasCompactSupport
    apply hZ.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hZ.isClosed
    intro x hx
    exact Metric.closedBall_subset_closedBall hT.le (by_contra fun h ↦
      hx (by unfold H; rw [hz h,inner_zero_right]))
  have he : (∫ x in U, f x - g x ∂S.area) = 0 := by
    have hq : (∫ x in U, D x + H x ∂S.area) = 0 := by
      rw [integral_add hD hH]
      exact add_eq_zero_iff_eq_neg.mpr h₀
    apply Eq.trans _ hq
    exact integral_congr_ae (Eventually.of_forall fun x ↦
      (radial_test_divergence hw hs hJ K x).symm)
  have hρ : Continuous (rad) := (S.proper.continuous.sub continuous_const).norm
  have hgf : Continuous g :=
    (hw.comp hρ).mul (hρ.mul (K.continuous_gradient.norm.pow 2))
  have hgz (x) (hx : x ∉ (shell)) : g x = 0 := by
    have hx0 : w ((rad) x) = 0 := notMem_support.mp fun h ↦ hx (hJ (subset_tsupport w h))
    simp only [g,hx0,zero_mul]
  have hg : Integrable g S.area := by
    apply hgf.integrable_of_hasCompactSupport
    have hc := S.proper.isCompact_preimage (isCompact_closedBall y 2)
    refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
    exact fun x hx ↦ shell_subset_outer (S := S) (y := y) (by_contra fun hn ↦ hx (hgz x hn))
  have hf : Integrable f S.area := by
    apply (((testTail_contDiff hw hs hJ).continuous.comp hρ).mul
      continuous_radialWork).integrable_of_hasCompactSupport
    have hc := S.proper.isCompact_preimage (isCompact_closedBall y 2)
    refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
    intro x hx
    by_contra hn
    rw [mem_preimage,Metric.mem_closedBall,dist_eq_norm] at hn
    exact hx (show testTail w ‖S.position x-y‖ * radialWork S y x = 0 by
      rw [testTail_zero (not_le.mp hn).le,zero_mul])
  rw [integral_sub hf.integrableOn hg.integrableOn] at he
  rw [(ball_flux_layer_for _ hw).2,(shell_flux_on K hU.measurableSet hw).2,
    setIntegral_eq_integral_of_forall_compl_eq_zero hgz]
  exact sub_eq_zero.mp he

private theorem localized_flux {U : Set M} (hU : IsOpen U)
    {T : ℝ} (hT : T < 2) (hc : IsCompact (U ∩ S.position ⁻¹' Metric.closedBall y T)) :
    ∀ᵐ r : ℝ, r ∈ Ioo 1 T →
      ballFluxFor S y (S.area.restrict U) r = sphereFluxOn K U r := by
  let := S.area_compact_finite
  have hi : IntegrableOn (ballFluxFor S y (S.area.restrict U)) J := by
    simpa using (ball_flux_layer_for (S := S) (y := y) (S.area.restrict U)
      (w := fun _ ↦ 1) continuous_const).1
  have hj : IntegrableOn (sphereFluxOn K U) J := by
    simpa using (shell_flux_on K hU.measurableSet (w := fun _ ↦ 1) continuous_const).1
  suffices ∀ᵐ r : ℝ, r ∈ Ioo 1 T →
      (ballFluxFor S y (S.area.restrict U) - sphereFluxOn K U) r = 0 by
    exact this.mono fun _ h hr ↦ sub_eq_zero.mp (h hr)
  have hsub : Ioo (1:ℝ) T ⊆ J := Ioo_subset_Ioo_right hT.le
  apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hi.sub hj).mono_set hsub).locallyIntegrableOn
  intro w hW hC hw
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := J) (by
    intro r hr
    rw [notMem_support.mp (show r ∉ support w from fun h ↦ hr (hsub (hw (subset_tsupport w h)))),
      zero_smul])]
  simp only [smul_eq_mul,Pi.sub_apply,mul_sub]
  rw [integral_sub (ball_flux_layer_for _ hW.continuous).1
    (shell_flux_on K hU.measurableSet hW.continuous).1,
    local_radial_test K hU hT hc hW.continuous hC hw,sub_self]

open TopologicalSpace

private theorem simultaneous_flux :
    ∀ᵐ r ∂volume.restrict J, ∀ A Z : Set M, IsCompact A → IsCompact Z → Disjoint A Z →
      S.position ⁻¹' Metric.closedBall y r = A ∪ Z → ∃ U, IsOpen U ∧ A ⊆ U ∧ Disjoint U Z ∧
        (∫ x in A, radialWork S y x ∂S.area) = sphereFluxOn K U r := by
  let := (countable_countableBasis M).to_subtype
  have hf (s : Finset (countableBasis M)) (t : ℚ) :
      ∀ᵐ r : ℝ, (t:ℝ) < 2 →
        IsCompact (basisPatch s ∩ S.position ⁻¹' Metric.closedBall y t) →
        r ∈ Ioo 1 (t:ℝ) → ballFluxFor S y (S.area.restrict (basisPatch s)) r =
          sphereFluxOn K (basisPatch s) r := by
    by_cases h : (t:ℝ) < 2 ∧ IsCompact (basisPatch s ∩ S.position ⁻¹' Metric.closedBall y t)
    · exact (localized_flux K (open_basisPatch s) h.1 h.2).mono fun _ hr _ _ ↦ hr
    exact Eventually.of_forall fun _ ht hc ↦ (h ⟨ht,hc⟩).elim
  have hh := ae_all_iff.mpr (fun s ↦ ae_all_iff.mpr (hf s))
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hh] with r hr hr'
  intro A Z ha hz hd he
  obtain ⟨s,t,h₁,h₂,hc,hA,hZ⟩ := patch_of_compact_split S.proper hr.2 ha hz hd he
  refine ⟨basisPatch s,open_basisPatch s,hA,hZ,?_⟩
  rw [← hr' s t h₂ hc ⟨hr.1,h₁⟩,ballFluxFor,
    Measure.restrict_restrict (Metric.isClosed_closedBall.preimage S.proper.continuous).measurableSet,
    he,union_inter_distrib_right,inter_eq_self_of_subset_left hA,hZ.symm.inter_eq,union_empty]

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
