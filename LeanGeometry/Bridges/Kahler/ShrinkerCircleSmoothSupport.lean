module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleSmoothOrbitFunction
import TauCeti.Topology.Algebra.ProperAction.Basic

/-! # Smooth orbit functions supported in a single circle chart

The orbit space is Hausdorff. A function vanishing off a compact subset
of one chart therefore vanishes locally outside that chart.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA MulAction
open scoped Manifold ContDiff Topology

/-- The circle acts properly on every Hamiltonian level, so the ordinary
orbit space of the level is Hausdorff. -/
theorem orbitQuotient_t2Space {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {w : ↥(closedForms n X)} [MulAction Circle X] [ContinuousSMul Circle X] [T2Space X]
    (hw : IsPositiveForm w) (u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0)
    (t : ℝ) : T2Space (orbitRel.Quotient Circle (hw.circleLevel u hgen t)) := by
  let : ContinuousSMul Circle (hw.circleLevel u hgen t) :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  let := TauCeti.properSMul_of_compactSpace Circle (hw.circleLevel u hgen t)
  infer_instance

namespace CircleQuotientChart

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] [T2Space X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

include hh in
/-- A smooth lift in one chart suffices on every chart when the orbit
function vanishes outside a compact subset of the first chart. -/
theorem contDiffOn_comp_proj_of_isCompact {φ : Q → ℝ} {K : Set Q}
    (hK : IsCompact K) (hV : K ⊆ C.V) (h0 : ∀ q, q ∉ K → φ q = 0)
    (hφ : ContDiffOn ℝ ∞ (φ ∘ C.proj) (C.U : Set (Fin (m + 2 - 1) → ℂ))) :
    ContDiffOn ℝ ∞ (φ ∘ D.proj) (D.U : Set (Fin (m + 2 - 1) → ℂ)) := by
  let := hw.orbitQuotient_t2Space u hgen t
  have hc : ContDiffOn ℝ ∞ (φ ∘ C.proj) (C.liftedOverlap D : Set E) :=
    hφ.mono fun _ hz ↦ hz.1
  have hd := C.contDiffOn_comp_proj_liftedOverlap D hh hc
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  by_cases hk : D.proj z ∈ K
  · exact hd.contDiffAt ((D.liftedOverlap C).isOpen.mem_nhds ⟨hz, hV hk⟩)
  · have hp := D.continuousOn_proj.continuousAt (D.isOpen_U.mem_nhds hz)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    exact (hp.eventually (hK.isClosed.isOpen_compl.eventually_mem hk)).mono fun _ ha ↦ h0 _ ha

end CircleQuotientChart

end LeanGeometry.Kahler.IsPositiveForm
