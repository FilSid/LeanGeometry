module

public import LeanGeometry.GMT.QValued.DLSApproxDiffOrthonormal
public import LeanGeometry.GMT.QValued.DLSDirichlet
import LeanGeometry.GMT.QValued.DLSProbeSobolev
import TauCeti.Analysis.Sobolev.W1p.CompactSupport

/-! # Compact changes and Dirichlet comparison for DLS first variations -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

/-- A perturbation supported inside a compact subset preserves all traces. -/
theorem SameSobolevTrace.of_eq_off_compact {E : Type*} [NormedAddCommGroup E]
    {u v : Source m → Sym E Q} (hu : MemMetricSobolev Ω 2 u)
    (hv : MemMetricSobolev Ω 2 v) {K : Set (Source m)} (hk : IsCompact K)
    (hs : K ⊆ (Ω : Set (Source m))) (he : ∀ᵐ x ∂μΩ, x ∉ K → u x = v x) :
    SameSobolevTrace Ω u v := by
  apply (sameSobolevTrace_iff_probe_sub_mem hu hv).mpr
  intro T
  apply W1p.mem_w1p0Submodule_of_isCompact (by simp) hk hs
  rw [← W1p.valueL_apply,map_sub]
  filter_upwards [he,Lp.coeFn_sub (W1p.valueL (dlsProbeW1p hu T))
    (W1p.valueL (dlsProbeW1p hv T)),dlsProbeW1p_value hu T,dlsProbeW1p_value hv T]
    with x hx hh hu' hv' hK
  rw [hh,Pi.sub_apply,hu',hv',hx hK,sub_self]

/-- The integrand in DLS (2.16), with columns in the Euclidean basis. -/
@[expose] def dlsSheetEnergy (M : Fin Q → Source m →L[ℝ] Source n) : ℝ :=
  ∑ j, ∑ i, ‖M i (EuclideanSpace.single j 1)‖ ^ 2

theorem dlsSheetEnergy_nonneg (M : Fin Q → Source m →L[ℝ] Source n) :
    0 ≤ dlsSheetEnergy M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Compare two labeled differentials through an interior variation,
using only variational traces. -/
theorem IsDirMinimizing.le_of_compact_variation
    (hmin : IsDirMinimizing Ω f) (hb : IsBounded (Ω : Set (Source m)))
    (hd : ∀ᵐ x ∂μΩ, HasApproxQFDerivAt f (a x) (L x) x)
    {b : Source m → Fin Q → Source n} {M : Source m → Fin Q → Source m →L[ℝ] Source n}
    (hg : MemMetricSobolev Ω 2 g) (hd' : ∀ᵐ x ∂μΩ, HasApproxQFDerivAt g (b x) (M x) x)
    {K : Set (Source m)} (hk : IsCompact K) (hs : K ⊆ (Ω : Set (Source m)))
    (he : ∀ᵐ x ∂μΩ, x ∉ K → g x = f x) :
    (∫ x, dlsSheetEnergy (L x) ∂μΩ) ≤ ∫ x, dlsSheetEnergy (M x) ∂μΩ := by
  obtain ⟨D,hD,hbest⟩ := hmin
  exact ((dls_dirichlet_of_approx hb hD.1 hd).2.unique hD).trans_le
    (hbest _ _ (dls_dirichlet_of_approx hb hg hd').2
      (SameSobolevTrace.of_eq_off_compact hg hD.1 hk hs he))

end LeanGeometry.QValued
