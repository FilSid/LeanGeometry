module

public import LeanGeometry.Ilmanen1995.UniformGraphDisks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Both readings of the exponent in Ilmanen (1995), p. 23

The exponent obtained from the preceding small parameter is defined in
every dimension at least two. The expression printed after (23) is also
valid in dimensions at least four. We keep the same scale, labels and
domain for either weakening of the stronger linear bound.
-/

namespace LeanGeometry.Ilmanen1995
open MeasureTheory Metric Set
open scoped ContDiff Manifold ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] {W : Measure (SurfaceVarifoldPoint E)} {p : E}
    {r t δ δ' ε K : ℝ} {m : ℕ} {V : Fin m → Measure (SurfaceVarifoldPoint E)}

public theorem HasConcentricGraphDisks.mono
    (h : HasConcentricGraphDisks W p r t δ V) (hδ : δ ≤ δ') :
    HasConcentricGraphDisks W p r t δ' V := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro j q hq
  obtain ⟨L, H, Ω, hL, h₀, hd, ho, hz, hcv, hi, hs, hn, he, hD, h₁, h₂, h₃, hb⟩ :=
    h.2.2 j q hq
  exact ⟨L, H, Ω, hL, h₀, hd, ho, hz, hcv, hi, hs, hn, he, hD, h₁, h₂, h₃, hb.trans hδ⟩

public theorem HasConcentricGraphDisks.rpow {γ : ℝ}
    (h : HasConcentricGraphDisks W p r t (K * ε) V)
    (hK : 0 ≤ K) (hε : ε ∈ Ioc (0:ℝ) 1) (hγ : γ ≤ 1) :
    HasConcentricGraphDisks W p r t (K * ε ^ γ) V := by
  have he := Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 hγ
  rw [Real.rpow_one] at he
  exact h.mono (mul_le_mul_of_nonneg_left he hK)

/-- Keep all four actual suprema on the same disk, with the exponent
derived from the earlier parameter and also the printed positive exponent
where the latter is defined. -/
public theorem HasConcentricGraphDisks.dimension_powers
    (h : HasConcentricGraphDisks W p r t (K * ε) V)
    (hK : 0 ≤ K) (hε : ε ∈ Ioc (0:ℝ) 1) (Q : SurfacePlane E) :
    let n : ℝ := Module.finrank ℝ E
    HasConcentricGraphDisks W p r t (K * ε ^ (1/(8*n*(2*n-3)))) V ∧
      (4 ≤ n → HasConcentricGraphDisks W p r t (K * ε ^ (1/(8*n*(n-3)))) V) := by
  intro n
  obtain ⟨L, hL, _⟩ := Q.property
  have hn : 2 ≤ n := by
    change 2 ≤ (Module.finrank ℝ E : ℝ)
    exact_mod_cast hL ▸ (Submodule.finrank_le L)
  constructor
  · apply h.rpow hK hε
    have hd : 1 ≤ 8*n*(2*n-3) := by nlinarith
    exact (div_le_iff₀ (zero_lt_one.trans_le hd)).mpr (by simpa)
  intro hn'
  apply h.rpow hK hε
  have hd : 1 ≤ 8*n*(n-3) := by nlinarith
  exact (div_le_iff₀ (zero_lt_one.trans_le hd)).mpr (by simpa)

end LeanGeometry.Ilmanen1995
