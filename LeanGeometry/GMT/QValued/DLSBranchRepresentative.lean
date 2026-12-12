module

public import LeanGeometry.GMT.QValued.DLSPairConformal
public import LeanGeometry.GMT.QValued.DLSUniformComparison
import LeanGeometry.GMT.QValued.DLSPlanarCollapseCenter

/-! # Proposition 5.1 for Sobolev classes

The null sets in the scaling identity may depend on the scale.
The nontriviality condition is invariant under a change of representative.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff ComplexConjugate
attribute [local instance] matchingMetric

variable {n k : ℕ}
local notation "X" => Source 2
local notation "Y" => Source n
local notation "𝔹" => ball (0:X) 1
local notation "𝒟" => dlsUnitBall X
local notation "𝔹c" => closedBall (0:X) 1

variable {m Q : ℕ} {α : ℝ}

/-- Upgrade one almost-everywhere identity per scale to simultaneous
pointwise identities for a continuous representative. -/
theorem dls_homogeneous_of_ae {f g : Source m → Sym (Source n) Q} {R : ℝ}
    (he : f =ᵐ[volume.restrict (ball 0 R)] g) (hc : ContinuousOn g (ball 0 R))
    (h : ∀ t : ℝ, 0 < t → ∀ᵐ x ∂volume.restrict (ball 0 R),
      t • x ∈ ball 0 R → f (t • x) = dilate (t ^ α) (f x)) :
    IsDLSHomogeneous g 0 R α := by
  intro y hy t ht hty
  simp only [sub_zero,zero_add] at hty ⊢
  let U := ball (0:Source m) R ∩ (fun x => t • x) ⁻¹' ball (0:Source m) R
  have hopen : IsOpen U := isOpen_ball.inter (isOpen_ball.preimage (by fun_prop))
  have hs : U ⊆ ball (0:Source m) R := inter_subset_left
  have hcont : ContinuousOn (fun x => g (t • x)) U :=
    hc.comp (show ContinuousOn (fun x => t • x) U by fun_prop) fun _ hx => hx.2
  have hcont' : ContinuousOn (fun x => dilate (t ^ α) (g x)) U :=
    (dls_dilate_lipschitz _).continuous.comp_continuousOn (hc.mono hs)
  have hte := (Measure.quasiMeasurePreserving_smul (volume : Measure (Source m)) ht.ne').ae
    ((ae_restrict_iff' measurableSet_ball).mp he)
  have heq : (fun x => g (t • x)) =ᵐ[volume.restrict U] fun x => dilate (t ^ α) (g x) := by
    filter_upwards [ae_restrict_of_ae hte,ae_restrict_of_ae_restrict_of_subset hs he,
      ae_restrict_of_ae_restrict_of_subset hs (h t ht),ae_restrict_mem hopen.measurableSet]
        with x hx he' h' hxU
    exact (hx hxU.2).symm.trans ((h' hxU.2).trans (congrArg (dilate (t ^ α)) he'))
  exact Measure.eqOn_of_ae_eq heq hcont hcont'
    (by rw [hopen.interior_eq]; exact subset_closure) (show y ∈ U from ⟨hy,hty⟩)

/-- Classification without a prior choice of a pointwise representative. -/
theorem dls_proposition_5_1_ae [NeZero n] [NeZero Q] {F : X → Sym Y Q}
    (hα : 0 < α) (hm : IsDirMinimizing 𝒟 F)
    (hh : ∀ t : ℝ, 0 < t → ∀ᵐ x ∂volume.restrict 𝔹,
      t • x ∈ 𝔹 → F (t • x) = dilate (t ^ α) (F x))
    (hz : ∀ᵐ x ∂volume.restrict 𝔹, sheetBarycenter (F x) = 0)
    (hn : ¬ F =ᵐ[volume.restrict 𝔹] fun _ => Sym.replicate Q 0) :
    ∃ k P s S b, DLSMonomialExpansion (dlsEssentialRep F) α k P s S b ∧
      (P = 1 → 2 ≤ S.card ∨ 0 < s) ∧
      ∀ g ∈ S, ∃ A : ℂ →L[ℝ] Source n, Function.Injective A ∧ g = dlsMonomial P k A := by
  obtain ⟨_,_,_,hr⟩ := dls_theorem_0_9 2 Q le_rfl
  obtain ⟨he,hc,_⟩ := hr n hm
  change F =ᵐ[volume.restrict 𝔹] dlsEssentialRep F at he
  change ContinuousOn (dlsEssentialRep F) 𝔹 at hc
  refine dls_proposition_5_1 hα hc (dls_homogeneous_of_ae he hc hh) (hm.congr_ae he) ?_ ?_
  · have h : (sheetBarycenter ∘ dlsEssentialRep F) =ᵐ[volume.restrict 𝔹] fun _ => 0 := by
      filter_upwards [he,hz] with x hx hz'
      exact (congrArg sheetBarycenter hx.symm).trans hz'
    exact fun _ hx => Measure.eqOn_of_ae_eq h
      (sheetBarycenter_lipschitz.continuous.comp_continuousOn hc) continuousOn_const
      (by rw [isOpen_ball.interior_eq]; exact subset_closure) hx
  · by_contra! h
    apply hn
    exact he.trans ((ae_restrict_mem measurableSet_ball).mono fun x hx => h x hx)

end LeanGeometry.QValued
