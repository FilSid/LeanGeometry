module

public import LeanGeometry.Ilmanen1995.GaussianMassScaling
public import LeanGeometry.Ilmanen1995.SlicewiseGaussianDefect
public import LeanGeometry.Ilmanen1995.SlicewiseCylinderBounds
import all LeanGeometry.Ilmanen1995.NativeGaussianWindow
import all LeanGeometry.Ilmanen1995.MovingWindowOscillation
import Mathlib.Tactic.Positivity

/-! # Monotonicity at arbitrary poles and terminal Gaussian density -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- At each fixed pole the Gaussian mass of the spatial area is finite,
nonnegative, at most D and nonincreasing up to the earlier of the
endpoint of the flow and the pole time. -/
public theorem surfaceGaussianMass_of_slicewise_proper_flow [Nonempty M]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (τ : ℝ) :
    let m := (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x)))
    let Z (s : ℝ) := surfaceGaussianMass (m s) y τ s
    let I := Ico 0 (min T τ)
    AntitoneOn Z I ∧ ∀ s ∈ I, Z s ∈ Icc 0 D ∧
      Integrable (fun z ↦ backwardGaussian 2 τ (z-y) s) (m s) := by
  intro m Z I
  let μ := smoothFlowArea F hF
  let J (s : ℝ) := ∫⁻ x, ENNReal.ofReal (backwardGaussian 2 τ (F (s,x)-y) s) ∂μ s
  have h₁ {s : ℝ} (hs : s ∈ I) : s ∈ Ico 0 T := ⟨hs.1,(lt_min_iff.mp hs.2).1⟩
  have h₂ {s : ℝ} (hs : s ∈ I) : s < τ := (lt_min_iff.mp hs.2).2
  have hJ (s : ℝ) (hs : s ∈ I) : J s ≤ ENNReal.ofReal D :=
    (gaussian_mass_and_dissipation_of_slicewise_proper_flow F hF hImm
      hs.1 le_rfl (h₂ hs) (h₁ hs).2 hProper hFlow y hD hInitial).1
  have he (s : ℝ) (hs : s ∈ I) : Z s = (J s).toReal :=
    surfaceGaussianMass_map (μ s) (hProper _ (h₁ hs)).continuous.measurable y (h₂ hs)
  constructor
  · intro a ha b hb hab
    obtain ⟨S,hS⟩ := exists_smooth_slices F hF hImm hProper (hb.1.trans_lt (h₁ hb).2)
    rw [he _ ha,he _ hb]
    apply ENNReal.toReal_mono ((hJ _ ha).trans_lt ENNReal.ofReal_lt_top).ne
    exact (le_add_right le_rfl).trans (gaussian_window_of_slicewise_proper_flow
      F hF hImm hProper hFlow y hD hInitial S hS ha.1 hab (h₁ hb).2 (h₂ hb))
  · intro s hs
    rw [he _ hs]
    refine ⟨⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono ENNReal.ofReal_ne_top (hJ _ hs)).trans_eq
      (ENNReal.toReal_ofReal hD)⟩,?_⟩
    have hc : Continuous (fun z ↦ backwardGaussian 2 τ (z-y) s) := by
      unfold backwardGaussian
      fun_prop
    refine ⟨hc.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
      (.of_forall fun _ ↦ (backwardGaussian_pos 2 (h₂ hs) _).le)).mpr ?_⟩
    unfold m
    rw [lintegral_map hc.measurable.ennreal_ofReal (hProper _ (h₁ hs)).continuous.measurable]
    exact (hJ _ hs).trans_lt ENNReal.ofReal_lt_top

/-- The one-sided terminal density exists independently of the
sequence of positive scales used to obtain a tangent flow. -/
public theorem exists_gaussian_density_of_slicewise_proper_flow [Nonempty M]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (hT : 0 < T) :
    let m := (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x)))
    ∃ d ∈ Icc 0 D, Tendsto (fun s ↦ surfaceGaussianMass (m s) y T s) (𝓝[<] T) (𝓝 d) := by
  intro m
  obtain ⟨hM,hB⟩ := surfaceGaussianMass_of_slicewise_proper_flow F hF hImm hProper hFlow y
    hD hInitial T
  simp only [min_self] at hM hB
  obtain ⟨d,hd,hl⟩ := antitone_limit_at_endpoint hT hM (fun s hs ↦ (hB s hs).1.1)
  refine ⟨d,⟨hd,le_of_tendsto hl ?_⟩,hl⟩
  filter_upwards [Ioo_mem_nhdsLT hT] with s hs
  exact (hB s (Ioo_subset_Ico_self hs)).1.2

end LeanGeometry.Ilmanen1995
