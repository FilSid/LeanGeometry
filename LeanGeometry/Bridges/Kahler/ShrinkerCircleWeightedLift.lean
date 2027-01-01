module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRicciPairings
import LeanGeometry.Bridges.Kahler.ShrinkerCircleCompactLift
import LeanGeometry.Analysis.TestFunctionExtension

/-! # Quotient cutoffs and test forms on a lifted overlap -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Set
open scoped Manifold ContDiff Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

variable {k : ℕ}

/-- Multiply a field by a weight on the orbit space and extend by zero off the chart. -/
@[expose] noncomputable def weightedLift (φ : Q → ℝ) (T : E → E [⋀^Fin k]→L[ℝ] ℂ) :
    E → E [⋀^Fin k]→L[ℝ] ℂ :=
  (C.U : Set (Fin (m + 2 - 1) → ℂ)).indicator fun z ↦ φ (C.proj z) • T z

@[simp] theorem weightedLift_apply (φ : Q → ℝ) (T : E → E [⋀^Fin k]→L[ℝ] ℂ)
    {z : E} (hz : z ∈ C.U) :
    C.weightedLift φ T z = φ (C.proj z) • T z :=
  indicator_of_mem hz _

/-- A compactly supported cutoff on the common image gives a test form
whose values agree with the weighted lift on the entire coordinate space. -/
theorem exists_testFunction_weightedLift {K : Set Q} {φ : Q → ℝ}
    {T : E → E [⋀^Fin k]→L[ℝ] ℂ}
    (hK : IsCompact K) (hKD : K ⊆ C.V ∩ D.V) (hzero : ∀ b ∉ K, φ b = 0)
    (hφ : ContDiffOn ℝ ∞ (φ ∘ C.proj) (C.liftedOverlap D : Set E))
    (hT : ContDiffOn ℝ ∞ T (C.liftedOverlap D : Set E)) :
    ∃ θ : 𝓓(C.liftedOverlap D, E [⋀^Fin k]→L[ℝ] ℂ), ⇑θ = C.weightedLift φ T := by
  have hc := C.isCompact_inter_preimage_proj hK (hKD.trans inter_subset_left)
  obtain ⟨θ, he, -⟩ := exists_testFunction_of_contDiffOn (U := C.liftedOverlap D)
    (f := fun z ↦ φ (C.proj z) • T z) hc (fun _ hz ↦ ⟨hz.1, (hKD hz.2).2⟩)
    (hφ.smul hT) (fun z hz hn ↦ by
      rw [hzero _ (fun h ↦ hn ⟨hz.1, h⟩)]
      exact _root_.zero_smul ℝ (T z))
  refine ⟨θ, funext fun z ↦ ?_⟩
  by_cases hz : z ∈ C.liftedOverlap D
  · exact (he z hz).trans (C.weightedLift_apply φ T hz.1).symm
  rw [θ.zero_on_compl hz]
  by_cases hu : z ∈ C.U
  · rw [C.weightedLift_apply φ T hu, hzero _ (fun h ↦ hz ⟨hu, (hKD h).2⟩)]
    exact (_root_.zero_smul ℝ (T z)).symm
  · exact (indicator_of_notMem hu _).symm

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Set Filter
open scoped Manifold ContDiff Topology Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))
local notation "H" => (stabilizer Circle x.val)

private theorem weightedLift_action {k : ℕ} (φ : Q → ℝ) {T : E → E [⋀^Fin k]→L[ℝ] ℂ}
    (hT : ∀ (g : H) (z : E), z ∈ C.liftedOverlap D →
      T z = (T (C.ρ g z)).compContinuousLinearMap ((C.ρ g).restrictScalars ℝ))
    (g : H) (z : E) (hz : z ∈ C.liftedOverlap D) :
    C.weightedLift φ T z = (C.weightedLift φ T (C.ρ g z)).compContinuousLinearMap
      ((C.ρ g).restrictScalars ℝ) := by
  let : SMul H (Fin (m + 2 - 1) → ℂ) := (linearSliceAction C.ρ).toSMul
  have hg : C.ρ g z ∈ C.U := C.U.smul_mem' g hz.1
  have he : C.proj (C.ρ g z) = C.proj z :=
    Quotient.sound (orbitRel_apply.mpr ⟨g.val, (C.σ_equivariant z hz.1 g).symm⟩)
  rw [C.weightedLift_apply φ T hz.1, C.weightedLift_apply φ T hg, he, hT g z hz]
  rfl

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

/-- A common cutoff supported in the overlap preserves the compatibility of
two fields. Their normalized smooth and ramification pairings agree separately. -/
theorem weightedLift_pairings_eq
    {K : Set Q} {φ : Q → ℝ} {T S : E → E [⋀^Fin (m + m)]→L[ℝ] ℂ}
    (hK : IsCompact K) (hV : K ⊆ C.V ∩ D.V) (hzero : ∀ b ∉ K, φ b = 0)
    (hφ : ContDiffOn ℝ ∞ (φ ∘ C.proj) (C.liftedOverlap D : Set E))
    (hψ : ContDiffOn ℝ ∞ (φ ∘ D.proj) (D.liftedOverlap C : Set E))
    (hT : ContDiffOn ℝ ∞ T (C.liftedOverlap D : Set E))
    (hS : ContDiffOn ℝ ∞ S (D.liftedOverlap C : Set E))
    (h₁ : ∀ (g : H) (z : E), z ∈ C.liftedOverlap D →
      T z = (T (C.ρ g z)).compContinuousLinearMap ((C.ρ g).restrictScalars ℝ))
    (h₂ : ∀ (g : stabilizer Circle x'.val) (z : E), z ∈ D.liftedOverlap C →
      S z = (S (D.ρ g z)).compContinuousLinearMap ((D.ρ g).restrictScalars ℝ))
    (he : ∀ (A : E → E) (z : E), z ∈ C.liftedOverlap D → A z ∈ D.liftedOverlap C →
      IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω A z → (∀ᶠ y in 𝓝 z, C.proj y = D.proj (A y)) →
      T z = (S (A z)).compContinuousLinearMap (fderiv ℝ A z)) :
    (C.smoothRicciPairing (C.weightedLift φ T), C.ramificationPairing (C.weightedLift φ T)) =
      (D.smoothRicciPairing (D.weightedLift φ S), D.ramificationPairing (D.weightedLift φ S)) := by
  obtain ⟨θ, hθ⟩ := C.exists_testFunction_weightedLift D hK hV hzero hφ hT
  obtain ⟨η, hη⟩ := D.exists_testFunction_weightedLift C hK
    (fun _ hb ↦ ⟨(hV hb).2, (hV hb).1⟩) hzero hψ hS
  have hθ₁ (g : H) (z : E) (hz : z ∈ C.liftedOverlap D) :
      θ z = (θ (C.ρ g z)).compContinuousLinearMap ((C.ρ g).restrictScalars ℝ) := by
    rw [hθ]
    exact C.weightedLift_action D φ h₁ g z hz
  have hη₂ (g : stabilizer Circle x'.val) (z : E) (hz : z ∈ D.liftedOverlap C) :
      η z = (η (D.ρ g z)).compContinuousLinearMap ((D.ρ g).restrictScalars ℝ) := by
    rw [hη]
    exact D.weightedLift_action C φ h₂ g z hz
  have ht (A : E → E) (z : E) (hz : z ∈ C.liftedOverlap D) (ha : A z ∈ D.liftedOverlap C)
      (hd : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω A z)
      (hq : ∀ᶠ y in 𝓝 z, C.proj y = D.proj (A y)) :
      θ z = (η (A z)).compContinuousLinearMap (fderiv ℝ A z) := by
    rw [hθ, hη, C.weightedLift_apply φ T hz.1, D.weightedLift_apply φ S ha.1,
      hq.self_of_nhds, he A z hz ha hd hq]
    rfl
  rw [← hθ, ← hη]
  exact Prod.ext (C.inv_card_smul_integral_pairedWedge_reducedRicci_eq D hh hp hθ₁ hη₂ ht
    (complexFrame (m + 1) ∘ Fin.cast (Eq.symm (add_add_add_comm m 1 m 1))))
    (C.inv_card_smul_sum_integral_ramification_eq D hh hp hθ₁ hη₂ ht)

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
