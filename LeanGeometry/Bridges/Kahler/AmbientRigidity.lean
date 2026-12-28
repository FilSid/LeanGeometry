module

public import LeanGeometry.Bridges.Kahler.HomogeneousCutoff
import LeanGeometry.Geometry.Kahler.ConeContraction
import Mathlib.Tactic.Linarith

/-! # Regular-locus rigidity using equations for the singular set

Apply the logarithmic cutoff argument to one ambient cone. The assumptions
on the potential φ are invariance, its complex Hessian, and local bounds
on regular values even at singular points. Ambient properness of f gives
the required uniform estimates. The radial coordinate vanishes exactly
over the specified vertex.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter MeasureTheory Set Real Topology
open scoped Manifold ContDiff

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
  [SigmaCompactSpace X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
private local instance : MeasurableSpace X := borel X


private theorem bound_on_compact {Z : Type*} {i : Z → Y} {p : Z → ℝ}
    (h : ∀ y : Y, ∃ D : ℝ, ∀ᶠ z in 𝓝 y, ∀ x, i x = z → |p x| ≤ D)
    {K : Set Y} (hk : IsCompact K) : ∃ D : ℝ, ∀ x, i x ∈ K → |p x| ≤ D := by
  refine hk.induction_on (p := fun s ↦ ∃ D : ℝ, ∀ x, i x ∈ s → |p x| ≤ D)
    ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨D,hD⟩
    exact ⟨D,fun x hx ↦ hD x (hst hx)⟩
  · rintro s t ⟨A,hA⟩ ⟨B,hB⟩
    exact ⟨max A B,fun x hx ↦ hx.elim
      (fun hs ↦ (hA x hs).trans (le_max_left _ _))
      (fun ht ↦ (hB x ht).trans (le_max_right _ _))⟩
  intro y _
  obtain ⟨D,hD⟩ := h y
  exact ⟨{z | ∀ x, i x = z → |p x| ≤ D},mem_nhdsWithin_of_mem_nhds hD,
    D,fun x hx ↦ hx x rfl⟩

/-- Conditional on the geometric realization of the regular locus, no
supplied weak equation, cutoff estimates or uniform orbit bounds are needed. -/
theorem rigidity_of_homogeneous [ConnectedSpace X] (hw : IsPositiveForm w) {f φ : FunR}
    (heq : hw.ricci + ddC n X f = w) (hwφ : ddC n X φ = w)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z)
    (hrot : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (φ ∘ e.val.symm) z (Complex.I • hw.chartGradient f e z) = 0)
    (hm : IsFiniteMeasure (hw.weightedVolume f))
    (hG : Integrable (hw.gradientSq f) (hw.weightedVolume f))
    {i : X → Y} (hi : IsEmbedding i) {F : Y → ℝ} (hF : IsProperMap F)
    (hlow : ∃ a, ∀ y, a ≤ F y) (hf : ∀ x, F (i x) = f x)
    (Φ : Flow ℝ X) (hflow : ∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (hw.chartGradient f e (e.val (Φ t x))) t)
    {ι : Type*} [Fintype ι] (h : Y → ι → ℂ) (α : ι → ℝ) (hc : Continuous h)
    (hr : ∀ y, h y ≠ 0 ↔ y ∈ range i)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((h ∘ i) ∘ e.val.symm) z)
    (hs : ∀ x t k, h (i (Φ t x)) k = (exp (α k * t) : ℂ) * h (i x) k)
    {d : ℕ} {q : Y → Fin d → ℂ} (hq : IsEmbedding q) {o : Y} (ho : q o = 0)
    {β : Fin d → ℝ} (hβ : ∀ k, 0 < β k)
    (hscale : ∀ x t k, q (i (Φ t x)) k = (exp (β k * t) : ℂ) * q (i x) k)
    (hb : ∀ y : Y, ∃ D : ℝ, ∀ᶠ z in 𝓝 y, ∀ x, i x = z → |φ x| ≤ D) :
    (∀ x, hw.driftLaplacian f (φ - f) x = 0) ∧
    (∃ b : ℝ, ∀ x, φ x = b + f x) ∧ hw.ricci = 0 ∧ ddC n X f = w ∧
    ∃ c : ℝ,
      let g : FunR := ContMDiffMap.const c + f
      ddC n X g = w ∧ (∀ (e : Chart n X) z, z ∈ e.val.target →
        hw.chartGradient g e z = hw.chartGradient f e z) ∧
      (∀ x, 0 ≤ g x) ∧ (∀ x, g x = 0 ↔ i x = o) ∧
      (∀ x, hw.gradientSq g x = 2 * g x) ∧
      (∀ x t, g (Φ t x) = exp (2 * t) * g x) ∧
      let P := {x : X // 0 < g x}
      ∃ e : (Ioi (0 : ℝ) × {x : P // √(2 * g x.val) = 1}) ≃ₜ P,
        (∀ r p, (e (r,p)).val = Φ (log r.val) p.val.val) ∧
        (∀ x, (e.symm x).1.val = √(2 * g x.val)) ∧
        (∀ x, (e.symm x).2.val.val = Φ (-log (√(2 * g x.val))) x.val) := by
  have hcut := hw.hasSublevelCutoffs_of_homogeneous f hm hG hi.isInducing
    hF hlow hf Φ hflow h α hc hr hh hs
  obtain ⟨a,ha'⟩ := hlow
  have hlo (x : X) : a ≤ f x := hf x ▸ ha' (i x)
  have hu (b : ℝ) : ∃ D, ∀ x, f x ≤ b → |φ x - f x| ≤ D := by
    obtain ⟨D,hD⟩ := bound_on_compact hb (hF.isCompact_preimage (isCompact_Icc (a := a) (b := b)))
    refine ⟨D + |a| + |b|, fun x hx ↦ ?_⟩
    have hv := hD x (show F (i x) ∈ Icc a b by rw [hf]; exact ⟨hlo x,hx⟩)
    obtain ⟨hp,hn⟩ := abs_le.mp hv
    rw [abs_le]
    constructor <;> linarith only [hp, hn, hx, hlo x, neg_le_abs a, le_abs_self b,
      abs_nonneg a, abs_nonneg b]
  obtain ⟨D,hD⟩ := hb o
  have hback := Φ.bounds_of_homogeneous hq.isInducing ho hβ hscale
    (φ := (φ : X → ℝ)) (L := -D) (C := D)
    (hD.mono fun y hy x hx ↦ abs_le.mp (hy x hx))
  have H := hw.rigidity_of_cutoffs heq hwφ ha hrot Φ hflow hback ⟨a,hlo⟩ hu hm hG hcut
  simpa only [Φ.stationary_iff_vertex hq.isInducing ho hβ hscale hq.injective hi.injective] using H

end LeanGeometry.Kahler.IsPositiveForm
