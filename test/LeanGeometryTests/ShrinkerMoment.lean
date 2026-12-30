module

import LeanGeometry.Bridges.Kahler.ShrinkerMomentHamiltonian
import LeanGeometry.Bridges.Kahler.ShrinkerMomentMinimum
import LeanGeometry.Geometry.Kahler.GradientCartan
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Complex Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (u : FunR) (x : X) :
    hw.momentOperator f a u x =
      preferredTrace w (ddC n X u).val x + a * u x - hw.gradientPair f u x / 2 := rfl

example (hw : IsPositiveForm w) (u : FunR) (x : X) :
    2 * hw.momentOperator f a u x = hw.driftLaplacian f u x + 2 * a * u x :=
  hw.two_mul_momentOperator f a u x

example (hw : IsPositiveForm w) (u : FunR) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    hw.momentOperator f a u (e.val.symm z) =
      ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X u) e z).trace.re + a * u (e.val.symm z) +
        fderiv ℝ (f ∘ e.val.symm) z (I • I • hw.chartGradient u e z) / 2 :=
  hw.momentOperator_apply f a u e hz

example (hw : IsPositiveForm w) (u : FunR) (c : ℝ) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    hw.chartGradient (u - ContMDiffMap.const c) e z = hw.chartGradient u e z :=
  hw.chartGradient_sub_const u c e hz

example (hw : IsPositiveForm w) (u : FunR) (c : ℝ) (x : X) :
    hw.momentOperator f a (u - ContMDiffMap.const c) x = hw.momentOperator f a u x - a * c :=
  hw.momentOperator_sub_const f a u c x

example (hw : IsPositiveForm w) (u : FunR) (c : ℝ) (x : X) :
    hw.momentOperator (f - ContMDiffMap.const c) a u x = hw.momentOperator f a u x :=
  hw.momentOperator_sub_const_left f c a u x

example (hw : IsPositiveForm w) (u : FunR) (e : Chart n X) {z : V}
    (hz : z ∈ e.val.target) (η : V) :
    η = I • hw.chartGradient u e z ↔
      ∀ v, w.val e z ![η,v] = -fderiv ℝ (u ∘ e.val.symm) z v :=
  hw.eq_rotated_gradient_iff u e hz η

-- No global hypotheses for the differential calculation.
example (hw : IsPositiveForm w) (he : hw.ricci + ddC n X f = a • w) (u : FunR)
    (hA : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient u e) z)
    (hi : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (f ∘ e.val.symm) z (I • hw.chartGradient u e z) = 0) :
    IsLocallyConstant (hw.momentOperator f a u) :=
  hw.isLocallyConstant_momentOperator he u hA hi

variable [T3Space X]

example (hs : IsKahlerRicciShrinker w f a) (c : ℝ) :
    IsKahlerRicciShrinker w (f - ContMDiffMap.const c) a :=
  hs.sub_const c

example (hs : IsKahlerRicciShrinker w f a)
    (hf : ∀ x, hs.positive.momentOperator f a f x = 0) {x : X} (hx : IsLocalMin f x) :
    hs.positive.scalar x = a * (f x + n) :=
  hs.scalar_eq_of_isLocalMin_moment hf hx

variable [ConnectedSpace X]

example (hs : IsKahlerRicciShrinker w f a) :
    ∃! c : ℝ, let F : FunR := f - ContMDiffMap.const c
      IsKahlerRicciShrinker w F a ∧ ∀ x, hs.positive.momentOperator F a F x = 0 :=
  hs.existsUnique_moment_normalization

example (hs : IsKahlerRicciShrinker w f a) : ∃ x : X, ∀ y, f x ≤ f y :=
  hs.exists_isMin_potential

example (hs : IsKahlerRicciShrinker w f a)
    (hf : ∀ x, hs.positive.momentOperator f a f x = 0) (hn : ∀ x, 0 ≤ f x) : f = 0 :=
  hs.eq_zero_of_nonneg_moment hf hn

example (hs : IsKahlerRicciShrinker w f a) (u : FunR)
    (hA : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hs.positive.chartGradient u e) z)
    (hi : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (f ∘ e.val.symm) z (I • hs.positive.chartGradient u e z) = 0) :
    ∃! c : ℝ, ∀ x, hs.positive.momentOperator f a (u - ContMDiffMap.const c) x = 0 :=
  hs.existsUnique_hamiltonian_normalization u hA hi

example (hs : IsKahlerRicciShrinker w f a) (u : FunR) (η : Chart n X → V → V)
    (hη : ∀ e z, z ∈ e.val.target → ContDiffAt ℂ ω (η e) z)
    (hu : ∀ e z, z ∈ e.val.target → ∀ v, w.val e z ![η e z,v] =
      -fderiv ℝ (u ∘ e.val.symm) z v)
    (hi : ∀ e z, z ∈ e.val.target → fderiv ℝ (f ∘ e.val.symm) z (η e z) = 0) :
    ∃ c : ℝ, let U : FunR := u - ContMDiffMap.const c
      ∀ e : Chart n X, ∀ z ∈ e.val.target, η e z = I • hs.positive.chartGradient U e z ∧
        ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X U) e z).trace.re + a * U (e.val.symm z) +
          fderiv ℝ (f ∘ e.val.symm) z (I • η e z) / 2 = 0 :=
  hs.exists_normalized_hamiltonian u η hη hu hi

-- For ξ = J∇f the unique Hamiltonian shift in (3.2) agrees with (3.1).
example (hs : IsKahlerRicciShrinker w f a) :
    ∃ c : ℝ, let F : FunR := f - ContMDiffMap.const c
      IsKahlerRicciShrinker w F a ∧ ∀ x, hs.positive.momentOperator f a F x = 0 ∧
        hs.positive.momentOperator F a F x = 0 := by
  obtain ⟨c, hc, -⟩ := hs.existsUnique_hamiltonian_normalization f hs.holomorphic
    (fun e _ hz ↦ hs.positive.chartGradient_rotated_zero f e hz)
  refine ⟨c, hs.sub_const c, fun x ↦ ⟨hc x, ?_⟩⟩
  rw [hs.positive.momentOperator_sub_const_left, hc]

variable [NoncompactSpace X]

example (hs : IsKahlerRicciShrinker w f a) (hf : ∀ x, hs.positive.momentOperator f a f x = 0) :
    ∃ x : X, f x < 0 ∧ range f = Ici (f x) :=
  hs.range_moment hf

example (hs : IsKahlerRicciShrinker w f a) (hf : ∀ x, hs.positive.momentOperator f a f x = 0) :
    (⨅ x, f x) < 0 :=
  hs.iInf_moment_lt_zero hf

-- The normalized Hamiltonian pairs with the original field ξ. Its image
-- contains 0 and 1, the two slices used in Sun–Zhang Lemma 3.3.
example (hs : IsKahlerRicciShrinker w f a) :
    ∃ F : FunR, IsKahlerRicciShrinker w F a ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
        w.val e z ![I • hs.positive.chartGradient f e z,v] = -fderiv ℝ (F ∘ e.val.symm) z v) ∧
      (⨅ x, F x) < 0 ∧ (∃ y, F y = 0) ∧ (∃ y, F y = 1) := by
  obtain ⟨c, ⟨hF, hf⟩, -⟩ := hs.existsUnique_moment_normalization
  obtain ⟨x, hx, hr⟩ := hF.range_moment hf
  refine ⟨_, hF, ?_, hF.iInf_moment_lt_zero hf, ?_, ?_⟩
  · intro e z hz
    apply (hs.positive.eq_rotated_gradient_iff _ e hz _).mp
    rw [hs.positive.chartGradient_sub_const f c e hz]
  · change (0 : ℝ) ∈ range ⇑(f - ContMDiffMap.const c : FunR)
    rw [hr]
    exact hx.le
  · change (1 : ℝ) ∈ range ⇑(f - ContMDiffMap.const c : FunR)
    rw [hr]
    exact hx.le.trans zero_le_one

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.momentOperator
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.two_mul_momentOperator
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.momentOperator_apply
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartGradient_sub_const
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.momentOperator_sub_const
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.momentOperator_sub_const_left
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.sub_const
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.existsUnique_moment_normalization
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.eq_rotated_gradient_iff
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.isLocallyConstant_momentOperator
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.existsUnique_hamiltonian_normalization
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_normalized_hamiltonian
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.scalar_eq_of_isLocalMin_moment
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_isMin_potential
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.eq_zero_of_nonneg_moment
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.range_moment
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.iInf_moment_lt_zero
