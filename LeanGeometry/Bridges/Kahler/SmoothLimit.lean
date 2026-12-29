module

public import LeanGeometry.Bridges.Kahler.PrimitiveRestriction
public import LeanGeometry.Geometry.Kahler.InverseMetric
public import LeanGeometry.Geometry.Kahler.MetricTrace
import LeanGeometry.Bridges.Kahler.LeviRegularity

/-! # A weak potential with constant metric trace

Apply the elliptic equation in each chart of the given metric, assemble
the smooth potential on the manifold and identify its complex Hessian.
The continuous representative and its weak matrix are the original data.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory TopologicalSpace Matrix KAWA Set Filter IsManifold
open scoped Distributions ContDiff ComplexOrder Topology Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "q" => euclideanModelEquiv n

/-- Smoothness and almost everywhere identification of the weak Hessian
when its metric trace is constant. -/
theorem IsPositiveForm.smooth_of_weak_metric_trace (hw : IsPositiveForm w)
    {g : X → ℝ} (hg : Continuous g) (L : Chart n X → V → M)
    (hL : ∀ e z, z ∈ e.val.target → (L e z).IsHermitian)
    {b : ℝ} (ht : ∀ e, ∀ᵐ y ∂MeasureTheory.volume.restrict (potentialDomain e ⊤),
      let z := (euclideanModelEquiv n).symm y
      ((metricMatrix w e z)⁻¹ * L e z).trace.re = b)
    (he : ∀ (e : Chart n X) (v : V), let D := potentialDomain e ⊤
      let H (y : E) := 2 * (star v ⬝ᵥ (L e ((euclideanModelEquiv n).symm y) *ᵥ v)).re
      LocallyIntegrableOn H D MeasureTheory.volume ∧ ∀ η : 𝓓(D, ℝ),
        (∫ y, weakLevi η (q v) y * g ((euclideanChart e).symm y)) = ∫ y, η y * H y) :
    ∃ p : C^∞⟮𝓘(ℝ, V), X; ℝ⟯, ⇑p = g ∧ ∀ e,
      ∀ᵐ y ∂MeasureTheory.volume.restrict (potentialDomain e ⊤),
        let z := (euclideanModelEquiv n).symm y
        L e z = metricMatrix (ddC n X p) e z := by
  have hs (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
      ContDiffAt ℝ ∞ (g ∘ e.val.symm) z := by
    let D := potentialDomain e ⊤
    let F := g ∘ (euclideanChart e).symm
    have hF : ContinuousOn F D :=
      hg.comp_continuousOn ((euclideanChart e).continuousOn_symm.mono inter_subset_left)
    obtain ⟨hc, hp⟩ := hw.contDiffOn_inverse_metric e
    have hh := contDiffOn_of_weakLevi_trace hF
      (fun y ↦ (metricMatrix w e ((euclideanModelEquiv n).symm y))⁻¹)
      (fun y ↦ L e ((euclideanModelEquiv n).symm y)) hc hp (b := b)
      (by
        filter_upwards [ae_restrict_mem D.isOpen.measurableSet, ht e] with y hy hy'
        exact ⟨hL e _ hy.1, hy'⟩) (he e)
    have hmem : q z ∈ D :=
      ⟨show (euclideanModelEquiv n).symm (q z) ∈ e.val.target by
        rwa [ContinuousLinearEquiv.symm_apply_apply], trivial⟩
    have hi : F ∘ q = g ∘ e.val.symm := by
      funext u
      change g (e.val.symm ((euclideanModelEquiv n).symm (q u))) = _
      rw [ContinuousLinearEquiv.symm_apply_apply]
      rfl
    rw [← hi]
    exact (hh.contDiffAt (D.isOpen.mem_nhds hmem)).comp z
      (euclideanModelEquiv n).contDiff.contDiffAt
  have hm : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ g := by
    let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
    intro x
    let e := achart V x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have hq := subset_maximalAtlas (I := 𝓘(ℝ, V)) (n := ∞) e.property
    have hd := contMDiffAt_iff_contDiffAt.mpr (hs e _ (e.val.map_source hx))
    apply (hd.comp x (contMDiffAt_of_mem_maximalAtlas hq hx)).congr_of_eventuallyEq
    filter_upwards [e.val.open_source.eventually_mem hx] with y hy
    exact congrArg g (e.val.left_inv hy).symm
  let p : C^∞⟮𝓘(ℝ, V), X; ℝ⟯ := ⟨g, hm⟩
  refine ⟨p, rfl, fun e ↦ ?_⟩
  let D := potentialDomain e ⊤
  have heq := ae_eq_leviMatrix_of_test (D := D) (g := g ∘ e.val.symm)
    (A := fun y ↦ L e ((euclideanModelEquiv n).symm y)) (fun _ hy ↦ hL e _ hy.1)
    (fun _ hy ↦ (hs e _ hy.1).of_le (by simp)) (he e)
  filter_upwards [heq, ae_restrict_mem D.isOpen.measurableSet] with y hy hyD
  exact hy.trans (metricMatrix_ddC p e hyD.1).symm

end LeanGeometry.Kahler
