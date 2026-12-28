module

public import LeanGeometry.Geometry.Kahler.MixedDensity
import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Localization for a mixed complex Hessian

A compactly supported scalar has complex Hessian supported on the same
closed set. Conversely, in an integral against a compactly supported
scalar we can localize the other potential near that set.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Set MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X]
local notation "V" => (Fin (n + 1) → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

variable {w : ↥(closedForms (n + 1) X)}
    (B : Fin n → ↥(closedForms (n + 1) X))

/-- Locality of the first Hessian slot at a point of the manifold. -/
theorem mixedDensity_ddC_congr (w : ↥(closedForms (n + 1) X)) {p q : FunR} {x : X}
    (h : (p : X → ℝ) =ᶠ[𝓝 x] q) :
    mixedDensity w (Fin.cons (ddC _ X p) B) x = mixedDensity w (Fin.cons (ddC _ X q) B) x := by
  let e := achart V x
  have he : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source he
  have ht := (e.val.continuousAt_symm hz).tendsto
  rw [e.val.left_inv he] at ht
  have hp : p ∘ e.val.symm =ᶠ[𝓝 (e.val x)] q ∘ e.val.symm := ht.eventually h
  have hA : (fun i ↦ metricMatrix
        ((Fin.cons (ddC _ X p) B : Fin (n + 1) → ↥(closedForms (n + 1) X)) i) e (e.val x)) =
      (fun i ↦ metricMatrix
        ((Fin.cons (ddC _ X q) B : Fin (n + 1) → ↥(closedForms (n + 1) X)) i) e (e.val x)) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cons_zero, metricMatrix, ddC_apply _ e hz, localDDC_congr hp]
    · simp only [Fin.cons_succ]
  rw [mixedDensity_apply, mixedDensity_apply, hA]

/-- Off the closed support the Hessian term vanishes, without any sign
restriction on the other factors. -/
theorem mixedDensity_ddC_eq_zero (w : ↥(closedForms (n + 1) X)) (p : FunR) {x : X}
    (hx : x ∉ tsupport p) : mixedDensity w (Fin.cons (ddC _ X p) B) x = 0 := by
  have he : (p : X → ℝ) =ᶠ[𝓝 x] (0 : FunR) := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [mixedDensity_ddC_congr B w he, map_zero,
    (mixedDensity w).map_coord_zero 0 (Fin.cons_zero _ _)]
  rfl

/-- A smooth compactly supported representative near a given compact
set. Two compact neighbourhoods suffice for smooth separation. -/
theorem exists_compact_representative [T2Space X] [SigmaCompactSpace X] (p : FunR)
    {K : Set X} (hK : IsCompact K) :
    ∃ q : FunR, HasCompactSupport q ∧ ∀ x ∈ K, (p : X → ℝ) =ᶠ[𝓝 x] q := by
  let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
  have := ChartedSpace.locallyCompactSpace V X
  obtain ⟨L, hL, hKL, _⟩ := exists_compact_between hK isOpen_univ (subset_univ _)
  obtain ⟨D, hD, hLD, _⟩ := exists_compact_between hL isOpen_univ (subset_univ _)
  obtain ⟨ρ, hzero, hone, _⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, V)
    (n := ⊤) isOpen_interior.isClosed_compl hL.isClosed
    (show Disjoint (interior D)ᶜ L from disjoint_compl_left.mono_right hLD)
  have hc : HasCompactSupport ρ := by
    refine HasCompactSupport.intro' hD hD.isClosed ?_
    exact fun x hx ↦ hzero (fun h ↦ hx (interior_subset h))
  refine ⟨ρ * p, hc.mul_right, fun x hx ↦ ?_⟩
  filter_upwards [isOpen_interior.mem_nhds (hKL hx)] with y hy
  change p y = ρ y * p y
  rw [show ρ y = 1 from hone (interior_subset hy), one_mul]

namespace IsPositiveForm

variable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ]

/-- A test and the potential differentiated in the first slot can be
interchanged without losing integrability when either has compact support. -/
theorem integrable_mul_mixedDensity_ddC (hw : IsPositiveForm w) (t p : FunR)
    (h : HasCompactSupport t ∨ HasCompactSupport p) :
    Integrable (fun x ↦ t x * mixedDensity w (Fin.cons (ddC _ X p) B) x) μ := by
  apply (t.contMDiff.continuous.mul (hw.mixedDensity_continuous _)).integrable_of_hasCompactSupport
  rcases h with ht | hp
  · exact ht.mul_right
  refine HasCompactSupport.intro' hp.isCompact (isClosed_tsupport _) fun x hx ↦ ?_
  rw [Pi.mul_apply, mixedDensity_ddC_eq_zero B w p hx, mul_zero]

end IsPositiveForm
end LeanGeometry.Kahler
