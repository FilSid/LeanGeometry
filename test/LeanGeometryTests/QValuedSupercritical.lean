module

import LeanGeometry.GMT.QValued.DLSEmbedCompact
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedSupercritical
open LeanGeometry.QValued MeasureTheory Set Filter TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric
variable {n Q : ℕ} {Ω : Opens (Source (n+1))} {p : ℝ≥0∞}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "X" => Source (n+1)
local notation "μ" => volume.restrict (Ω : Set X)
universe u v

example (hb : Bornology.IsBounded (Ω : Set X))
    (h : IsDLSLipschitzDomain Ω) (hp : ↑(n+1 : ℕ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {Q : ℕ} (f : X → Sym E Q) (b : Fin (n+1) → X → ℝ)
      (P : Sym E Q), IsSobolevBound Ω p f b → f =ᵐ[μ] dlsEssentialRep f ∧
        ∀ x ∈ Ω, ∀ y ∈ Ω, matchingDist (dlsEssentialRep f x) (dlsEssentialRep f y) ≤
          C * dlsSobolevSize Ω p f b P * dist x y ^ (1 - ↑(n+1 : ℕ) / p).toReal :=
  dls_supercritical_holder.{u} hb h hp

example (hb : Bornology.IsBounded (Ω : Set X))
    (h : IsDLSLipschitzDomain Ω) (hp : ↑(n+1 : ℕ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [FiniteDimensional ℝ F] {Q : ℕ} (f : X → Sym F Q), MemMetricSobolev Ω p f →
        ∃ b, IsLeastSobolevBound Ω p f b ∧ f =ᵐ[μ] dlsEssentialRep f ∧
          ∀ (P : Sym F Q), ∀ x ∈ Ω,
            matchingDist (dlsEssentialRep f x) P ≤ C * dlsSobolevSize Ω p f b P ∧
            ∀ y ∈ Ω, matchingDist (dlsEssentialRep f x) (dlsEssentialRep f y) ≤
              C * dlsSobolevSize Ω p f b P * dist x y ^ (1 - ↑(n+1 : ℕ) / p).toReal :=
  dls_supercritical_embedding.{u} hb h hp

example (hb : Bornology.IsBounded (Ω : Set X))
    (h : IsDLSLipschitzDomain Ω) (hp : ↑(n+1 : ℕ) < p)
    (f : ℕ → X → Sym E Q) (b : ℕ → Fin (n+1) → X → ℝ) (P : Sym E Q) (M : ℝ)
    (hf : ∀ k, MemMetricSobolev Ω p (f k)) (hleast : ∀ k, IsLeastSobolevBound Ω p (f k) (b k))
    (hM : ∀ k, dlsSobolevSize Ω p (f k) (b k) P ≤ M) :
    (∀ k, f k =ᵐ[μ] dlsEssentialRep (f k)) ∧
    ∃ (σ : ℕ → ℕ) (g : X → Sym E Q), StrictMono σ ∧
      TendstoUniformlyOn (fun k => dlsEssentialRep (f (σ k))) g atTop (Ω : Set X) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Ω, ∀ y ∈ Ω,
        matchingDist (g x) (g y) ≤ K * dist x y ^ (1 - ↑(n+1 : ℕ) / p).toReal) ∧
      ∀ β : ℝ, 0 < β → β < (1 - ↑(n+1 : ℕ) / p).toReal → ∀ ε : ℝ, 0 < ε →
        ∀ {Z : Type v} [NormedAddCommGroup Z], ∀ᶠ k in atTop,
          ∀ F : Sym E Q → Z, LipschitzWith 1 F → ∀ x ∈ Ω, ∀ y ∈ Ω,
            ‖(F (dlsEssentialRep (f (σ k)) x) - F (g x)) -
             (F (dlsEssentialRep (f (σ k)) y) - F (g y))‖ ≤ ε * dist x y ^ β :=
  dls_proposition_2_11_iii_corrected hb h hp f b P M hf hleast hM


assert_no_sorry LeanGeometry.QValued.dls_holder_interpolation
assert_no_sorry LeanGeometry.QValued.dls_holder_compact
assert_no_sorry LeanGeometry.QValued.dls_supercritical_holder
assert_no_sorry LeanGeometry.QValued.dls_supercritical_embedding
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_11_iii_corrected

end LeanGeometryTests.QValuedSupercritical
