module

public import LeanGeometry.GMT.QValued.DLSEmbedProbe
public import LeanGeometry.GMT.QValued.DLSTraceChartGeometry
public import LeanGeometry.GMT.QValued.MatchingTopology
import LeanGeometry.GMT.QValued.DLSRellichScalar
public import LeanGeometry.GMT.QValued.DLSMetricCompactness
import LeanGeometry.GMT.QValued.IntrinsicEnergy

/-! # DLS Propositions 2.11(i–ii) and 4.6

For m = n + 1, the inequality 1/p - 1/m ≤ 1/q covers precisely the
finite exponents requested in the two parts. Strict inequality gives
compactness. In particular, when p = m every finite q is allowed and
has compact inclusion. All norms use the matching metric.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric
attribute [local instance] matchingBorel

variable {n : ℕ} {Ω : Opens (Source (n+1))} {p q : ℝ≥0}
local notation "X" => Source (n+1)
local notation "μ" => volume.restrict (Ω : Set X)
universe u

/-- The Lᵠ estimate in (4.13) works with any constant base point and any
common Sobolev majorants, with the same constant for all targets. -/
theorem dls_embedding_le (hb : Bornology.IsBounded (Ω : Set X)) (h : IsDLSLipschitzDomain Ω)
    (hp : 1 ≤ p) (hm : p ≤ ↑(n+1 : ℕ)) (hq : 1 ≤ q)
    (hsub : (p : ℝ)⁻¹ - ((n+1 : ℕ) : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type u} [NormedAddCommGroup E] {Q : ℕ} (f : X → Sym E Q)
      (b : Fin (n+1) → X → ℝ) (P : Sym E Q), IsSobolevBound Ω p f b →
      MemLp (fun x => matchingDist (f x) P) q μ ∧
      (eLpNorm (fun x => matchingDist (f x) P) q μ).toReal ≤ C * dlsSobolevSize Ω p f b P := by
  let : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp⟩
  obtain ⟨C,hC,hk⟩ := dls_scalar_embedding hb h.charts hm hq hsub
  refine ⟨C,hC,?_⟩
  intro E _ Q f b P hb'
  obtain ⟨w,hw,hle⟩ := hb'.centered_probe hb P P
  simp only [matchingDist_self, sub_zero] at hw
  exact ⟨(hk w).1.ae_eq hw,by
    rw [← eLpNorm_congr_ae hw]
    exact (hk w).2.trans (mul_le_mul_of_nonneg_left hle hC)⟩

/-- DLS 4.6 and 2.11(i–ii), including strong convergence in matching
distance and measurability of the limit. The bound for the sequence only
uses one fixed reference point P. -/
theorem dls_proposition_4_6 (hb : Bornology.IsBounded (Ω : Set X)) (h : IsDLSLipschitzDomain Ω)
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
              atTop (𝓝 0)) := by
  let : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp⟩
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨C,hC,hk⟩ := dls_embedding_le.{u} hb h hp hm hq hsub
  refine ⟨C,hC,?_⟩
  intro E _ _ _ Q
  constructor
  · intro f hf
    obtain ⟨b,hle⟩ := hf.exists_least_bound Ω.isOpen hb
    exact ⟨b,hle,fun P => hk f b P hle.1⟩
  intro hstrict f b P M hf hleast hM
  apply dls_metric_compactness_all (p := q) (by exact_mod_cast hq) ENNReal.coe_ne_top f
    (fun k => (hf k).2.1) (fun k T => (hk _ _ T (hleast k).1).1)
  intro σ T
  choose w hw hle using fun k => (hleast (σ k)).1.centered_probe hb P T
  obtain ⟨φ,v,hφ,hv,hl⟩ := dls_scalar_rellich hb h.charts hm hq hstrict w
    (M := M) (fun k => (hle k).trans (hM _))
  refine ⟨φ,fun x => v x + matchingDist P T,hφ,hv.add (memLp_const _),?_⟩
  apply hl.congr'
  refine .of_forall fun k => eLpNorm_congr_ae ?_
  filter_upwards [hw (φ k)] with x hx
  rw [Pi.sub_apply,hx]
  ring

end LeanGeometry.QValued
