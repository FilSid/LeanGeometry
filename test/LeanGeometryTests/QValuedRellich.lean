module

import LeanGeometry.GMT.QValued.Compactness
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedRellich
open LeanGeometry.QValued MeasureTheory Set Filter TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric matchingBorel
variable {n : ℕ} {Ω : Opens (Source (n+1))}
local notation "X" => Source (n+1)
local notation "μ" => volume.restrict (Ω : Set X)
universe u

example {p : ENNReal} [Fact (1 ≤ p)] (hb : Bornology.IsBounded (Ω : Set X))
    (h : IsDLSLipschitzDomain Ω) (w : W1p volume Ω p) :
    ∃ u : W1p volume (⊤ : Opens X) p, W1p.restrictL (le_top : Ω ≤ ⊤) u = w :=
  dls_w1p_extension_all hb h.charts w

example {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hb : Bornology.IsBounded (Ω : Set X)) (h : IsDLSLipschitzDomain Ω) :
    IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := p)) :=
  dls_isCompactOperator_valueL_all hp hb h.charts

variable {p q : ℝ≥0}

example [Fact (1 ≤ (p : ℝ≥0∞))] (hb : Bornology.IsBounded (Ω : Set X))
    (h : HasDLSBoundaryCharts Ω) (hp : p ≤ ↑(n+1 : ℕ)) (hq : 1 ≤ q)
    (hsub : (p : ℝ)⁻¹ - ((n+1 : ℕ) : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : W1p volume Ω p,
      MemLp (W1p.value w : X → ℝ) q (volume.restrict (Ω : Set X)) ∧
      (eLpNorm (W1p.value w : X → ℝ) q (volume.restrict (Ω : Set X))).toReal ≤ C * ‖w‖ :=
  dls_scalar_embedding hb h hp hq hsub

example [Fact (1 ≤ (p : ℝ≥0∞))] (hb : Bornology.IsBounded (Ω : Set X))
    (h : HasDLSBoundaryCharts Ω) (hp : p ≤ ↑(n+1 : ℕ)) (hq : 1 ≤ q)
    (hsub : (p : ℝ)⁻¹ - ((n+1 : ℕ) : ℝ)⁻¹ < (q : ℝ)⁻¹)
    (w : ℕ → W1p volume Ω p) {M : ℝ} (hw : ∀ k, ‖w k‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (v : X → ℝ), StrictMono φ ∧ MemLp v q (volume.restrict (Ω : Set X)) ∧
      Tendsto (fun k => eLpNorm ((W1p.value (w (φ k)) : X → ℝ) - v) q
        (volume.restrict (Ω : Set X))) atTop (𝓝 0) :=
  dls_scalar_rellich hb h hp hq hsub w hw

example (hb : Bornology.IsBounded (Ω : Set X)) (h : IsDLSLipschitzDomain Ω)
    (hp : 1 ≤ p) (hm : p ≤ ↑(n+1 : ℕ)) (hq : 1 ≤ q)
    (hsub : (p : ℝ)⁻¹ - ((n+1 : ℕ) : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type u} [NormedAddCommGroup E] {Q : ℕ} (f : X → Sym E Q)
      (b : Fin (n+1) → X → ℝ) (P : Sym E Q), IsSobolevBound Ω p f b →
      MemLp (fun x => matchingDist (f x) P) q μ ∧
      (eLpNorm (fun x => matchingDist (f x) P) q μ).toReal ≤ C * dlsSobolevSize Ω p f b P :=
  dls_embedding_le.{u} hb h hp hm hq hsub

example (hb : Bornology.IsBounded (Ω : Set X)) (h : IsDLSLipschitzDomain Ω)
    (hp : 1 ≤ p) (hm : p ≤ ↑(n+1 : ℕ)) (hq : 1 ≤ q)
    (hsub : (p : ℝ)⁻¹ - ((n+1 : ℕ) : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {Q : ℕ},
      (∀ f : X → Sym E Q, MemMetricSobolev Ω p f →
        ∃ b, IsLeastSobolevBound Ω p f b ∧ ∀ P,
          MemLp (fun x => matchingDist (f x) P) q μ ∧
          (eLpNorm (fun x => matchingDist (f x) P) q μ).toReal ≤ C * dlsSobolevSize Ω p f b P) ∧
      ((p : ℝ)⁻¹ - ((n+1 : ℕ) : ℝ)⁻¹ < (q : ℝ)⁻¹ →
        ∀ (f : ℕ → X → Sym E Q) (b : ℕ → Fin (n+1) → X → ℝ) (P : Sym E Q) (M : ℝ),
          (∀ k, MemMetricSobolev Ω p (f k)) → (∀ k, IsLeastSobolevBound Ω p (f k) (b k)) →
          (∀ k, dlsSobolevSize Ω p (f k) (b k) P ≤ M) →
          ∃ (φ : ℕ → ℕ) (F : X → Sym E Q), StrictMono φ ∧ AEMeasurable F μ ∧
            (∀ T, MemLp (fun x => matchingDist (F x) T) q μ) ∧
            Tendsto (fun k => eLpNorm (fun x => matchingDist (f (φ k) x) (F x)) q μ)
              atTop (𝓝 0)) :=
  dls_proposition_4_6.{u} hb h hp hm hq hsub


assert_no_sorry LeanGeometry.QValued.IsWeakPartial.hasWeakLineDerivOn_all
assert_no_sorry LeanGeometry.QValued.dls_w1p_of_weak_partials_all
assert_no_sorry LeanGeometry.QValued.dls_cutoff_transfer_all
assert_no_sorry LeanGeometry.QValued.dls_w1p_extension_all
assert_no_sorry LeanGeometry.QValued.dls_w1p_extension_bound
assert_no_sorry LeanGeometry.QValued.dls_isCompactOperator_valueL_all
assert_no_sorry LeanGeometry.QValued.dls_metric_compactness_all
assert_no_sorry LeanGeometry.QValued.IsSobolevBound.centered_probe
assert_no_sorry LeanGeometry.QValued.dlsSobolevSize
assert_no_sorry LeanGeometry.QValued.dls_scalar_embedding
assert_no_sorry LeanGeometry.QValued.dls_scalar_rellich
assert_no_sorry LeanGeometry.QValued.dls_embedding_le
assert_no_sorry LeanGeometry.QValued.dls_proposition_4_6

end LeanGeometryTests.QValuedRellich
