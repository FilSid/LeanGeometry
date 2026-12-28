module

public import LeanGeometry.Geometry.Kahler.FiberDensityConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Local L¹ convergence by the first trace error

Pulling a measurable base factor into the common vertical weight
transfers it to the base with the same constant. A local upper bound
on the remaining volume error gives L¹ convergence of the densities.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {π : X → E} {ν : Measure X} {μ : Measure E}

/-- A base multiplier can be inserted before or after pushing forward
a weighted measure. -/
theorem map_density_mul_base (hπ : Measurable π) {v : X → ℝ}
    (hv : Measurable v) (hn : ∀ x, 0 ≤ v x)
    {c : ℝ} (hc : 0 ≤ c)
    (hV : (ν.withDensity (fun x ↦ ENNReal.ofReal (v x))).map π = ENNReal.ofReal c • μ)
    {g : E → ℝ} (hg : Measurable g) :
    (ν.withDensity (fun x ↦ ENNReal.ofReal (v x * g (π x)))).map π =
      μ.withDensity (fun y ↦ ENNReal.ofReal (c * g y)) := by
  let w := fun x ↦ ENNReal.ofReal (v x)
  let a := fun y ↦ ENNReal.ofReal (g y)
  have hw : Measurable w := hv.ennreal_ofReal
  have ha : Measurable a := hg.ennreal_ofReal
  have he : (fun x ↦ ENNReal.ofReal (v x * g (π x))) = w * (a ∘ π) :=
    funext fun x ↦ ENNReal.ofReal_mul (hn x)
  have hf : (fun y ↦ ENNReal.ofReal (c * g y)) = ENNReal.ofReal c • a :=
    funext fun _ ↦ ENNReal.ofReal_mul hc
  rw [he,hf,withDensity_mul ν hw (ha.comp hπ),withDensity_smul _ ha,
    ← withDensity_smul_measure,← hV]
  ext U hU
  rw [Measure.map_apply hπ hU,withDensity_apply _ (hπ hU),withDensity_apply _ hU,
    setLIntegral_map hU ha hπ]
  rfl

/-- Local L¹ convergence of full volume densities to the determinant
term from the common vertical pushforward and a first mass bound. -/
theorem tendsto_eLpNorm_of_vertical_error [SigmaFinite μ] {ι : Type*} {l : Filter ι}
    (hπ : Measurable π) {K : Set E} (hK : MeasurableSet K)
    {v u m : ι → X → ℝ} {f : ι → E → ℝ} {g : E → ℝ} {c L : ℝ}
    (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hv : ∀ j, Measurable (v j)) (hn : ∀ j x, 0 ≤ v j x)
    (hg : Measurable g) (hg₀ : ∀ᵐ y ∂μ, 0 ≤ g y) (hgπ : ∀ᵐ x ∂ν, 0 ≤ g (π x))
    (hf : ∀ j, Measurable (f j)) (hf₀ : ∀ j y, 0 ≤ f j y)
    (hV : ∀ j, (ν.withDensity (fun x ↦ ENNReal.ofReal (v j x))).map π = ENNReal.ofReal c • μ)
    (hU : ∀ j, (ν.withDensity (fun x ↦ ENNReal.ofReal (u j x))).map π =
      μ.withDensity (fun y ↦ ENNReal.ofReal (f j y)))
    (hle : ∀ j, ∀ᵐ x ∂ν, v j x * g (π x) ≤ u j x)
    (hbound : ∀ j, ∀ᵐ x ∂ν, π x ∈ K → u j x - v j x * g (π x) ≤ L * m j x)
    (hmass : Tendsto (fun j ↦ ∫⁻ x in π ⁻¹' K, ENNReal.ofReal (m j x) ∂ν) l (𝓝 0)) :
    (∀ j, ∀ᵐ y ∂μ, c * g y ≤ f j y) ∧
      Tendsto (fun j ↦ eLpNorm (f j - (fun y ↦ c * g y)) 1 (μ.restrict K)) l (𝓝 0) := by
  have h (j : ι) := ae_le_and_eLpNorm_sub_eq_of_map_withDensity
    (g := fun y ↦ c * g y) (u := fun x ↦ v j x * g (π x)) hπ
    ((hv j).mul (hg.comp hπ)) (hgπ.mono fun x hx ↦ mul_nonneg (hn j x) hx)
    (hle j) (measurable_const.mul hg) (hf j).aemeasurable (hg₀.mono fun _ hy ↦ mul_nonneg hc hy)
    (Eventually.of_forall (hf₀ j)) (map_density_mul_base hπ (hv j) (hn j) hc (hV j) hg) (hU j)
  refine ⟨fun j ↦ (h j).1,?_⟩
  have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal L) hmass (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ bot_le) ?_
  intro j
  dsimp only
  rw [(h j).2 K hK,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (hbound j),ae_restrict_mem (hπ hK)] with x hx hk
  rw [← ENNReal.ofReal_mul hL]
  exact ENNReal.ofReal_le_ofReal (hx hk)

end LeanGeometry.Kahler
