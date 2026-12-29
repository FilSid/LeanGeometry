module

import LeanGeometry.Geometry.Kahler.HorizontalRadial
import Mathlib.Util.AssertNoSorry
import LeanGeometry.Bridges.Kahler.ShrinkerFibration
import LeanGeometry.Bridges.Kahler.ShrinkerRegularGeometry
import LeanGeometry.Bridges.Kahler.ShrinkerHomogeneousBound

open LeanGeometry.Kahler
open KAWA Complex Filter Matrix Set
open scoped Topology Manifold ContDiff RealInnerProductSpace

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv d
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

example
    (Z : X → V(d))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (p : FunR) (hn : ∀ x, 2 * p x = ∑ i, ‖Z x i‖ ^ 2)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (u v : E) :
    let F := T ∘ (Z ∘ e.val.symm) ∘ S
    chartRealMetric (ddC n X p) e y u v = ⟪fderiv ℝ F y u, fderiv ℝ F y v⟫ :=
  chartRealMetric_ddC_half_sum_norm_sq Z hh p hn e hy u v

example (hw : IsPositiveForm w)
    (Z : X → V(d))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (p : FunR) (hn : ∀ x, 2 * p x = ∑ i, ‖Z x i‖ ^ 2)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    {U W : E → E} (hu : DifferentiableAt ℝ U y) (hv : DifferentiableAt ℝ W y)
    (hU : ∀ᶠ x in 𝓝 y, ((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ
      S (U x) = S (U x))
    (hV : ∀ᶠ x in 𝓝 y, ((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ
      S (W x) = S (W x)) :
    let P := (metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)
    let L := fderiv ℝ W y (U y) - fderiv ℝ U y (W y)
    let D := chartRealCovDeriv w e W y (U y)
    P ^ 2 = P → P *ᵥ S L = S L ∧ P *ᵥ S D = S D :=
  hw.horizontal_of_half_sum_norm_sq Z hh p hn e hy hu hv hU hV

assert_no_sorry chartRealMetric_ddC_half_sum_norm_sq
assert_no_sorry IsPositiveForm.horizontal_of_half_sum_norm_sq

-- Application to the original shrinker, before taking harmonic coordinate gradients.
open MeasureTheory
open Real (exp)

example [T3Space X] [ConnectedSpace X] {f : FunR} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (k : ℕ) (π : X → V(k)) (G p : FunR), k ≤ n ∧ IsProperMap π ∧
      Function.Surjective π ∧ regularValues n k π id = univ ∧
      (∀ x, p x = G x / a) ∧ (∀ x, 2 * p x = ∑ i, ‖π x i‖ ^ 2) ∧
      ∀ (e : Chart n X) (y : E), S y ∈ e.val.target →
        let P := fun z ↦ (metricMatrix w e (S z))⁻¹ * metricMatrix (ddC n X p) e (S z)
        P y ^ 2 = P y ∧ (P y).trace = (k : ℂ) ∧
        (∀ v, P y *ᵥ S v = S v →
          chartRealCovDeriv w e (hs.positive.chartRealGradient p e) y v = v) ∧
        ∀ (U W : E → E), DifferentiableAt ℝ U y → DifferentiableAt ℝ W y →
          (∀ᶠ x in 𝓝 y, P x *ᵥ S (U x) = S (U x)) →
          (∀ᶠ x in 𝓝 y, P x *ᵥ S (W x) = S (W x)) →
          let L := fderiv ℝ W y (U y) - fderiv ℝ U y (W y)
          let D := chartRealCovDeriv w e W y (U y)
          P y *ᵥ S L = S L ∧ P y *ᵥ S D = S D := by
  obtain ⟨k, Φ, π, hd, hγ, hπ, ho, _, hh, _, hconn, hr, hRate, _, ⟨c, hRad⟩,
    _, _, _, _, _, _, _, hlog, _⟩ := hs.exists_direct_image_submersion hR
  have hC := fun y ↦ (hconn y).2.2
  let τ : Fin n ≃ Fin k ⊕ Fin (n - k) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_sum, Nat.add_sub_of_le hd])
  obtain ⟨b, G, p, hp, hl, -, -, hG, hlim⟩ :=
    hs.smooth_limit_of_regular_fibers hR Φ hγ τ hπ ho (continuous_id (X := V(k))) hh
      (fun _ ↦ ae_of_all _ fun _ ↦ by rw [hr]; exact mem_univ _) (fun y _ ↦ hC y)
      (by
        intro _ e z hz _
        obtain ⟨C, hC₀, h⟩ := hs.homogeneous_differential_bound hR Φ hγ hh (fun _ ↦ a) hRate
          (isCompact_singleton (x := e.val.symm z))
        exact ⟨C, hC₀, h e z hz (mem_singleton _)⟩) (fun _ ↦ hlog)
  have hq (x : X) : G x = (a / 2) * ∑ j, ‖π x j‖ ^ 2 := by
    exact eq_of_tendsto_exp_mul_add (b := b) (c := c) (g := fun t ↦ f (Φ t x)) (mul_pos zero_lt_two hs.scale_pos)
      (by simpa only [neg_mul] using (hl.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x))
      (by simpa only [neg_mul] using (hRad.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x))
  have hnorm (x : X) : 2 * p x = ∑ j, ‖π x j‖ ^ 2 := by
    rw [hp, hq, ← mul_div_assoc, div_eq_iff hs.scale_pos.ne']
    ring
  refine ⟨k, π, G, p, hd, hπ, ho, hr, hp, hnorm, ?_⟩
  intro e y hy P
  have hP := (hlim e).2 _ hy
  refine ⟨hP.1, hP.2.1, ?_, fun _ _ hu hv hU hW ↦
    hs.positive.horizontal_of_half_sum_norm_sq π hh p hnorm e hy hu hv hU hW hP.1⟩
  intro v hv
  have h := hs.chartRealCovDeriv_eq_projection_of_limit G p hp hG (d := k)
    (fun e z hz ↦ ⟨((hlim e).2 z hz).1, ((hlim e).2 z hz).2.1,
      ((hlim e).2 z hz).2.2.1⟩) e hy v
  rw [h, hv, ContinuousLinearEquiv.apply_symm_apply]
