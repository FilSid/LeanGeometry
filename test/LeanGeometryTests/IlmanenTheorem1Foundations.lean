module

import LeanGeometry.Ilmanen1995
import Mathlib.Util.AssertNoSorry

/-! # Independent public client tests for Ilmanen (1995), Theorem 1 verified foundations

Each `example` states its expected conclusion explicitly and independently of the
theorem under test, covering the verified Theorem 1 prerequisites landed at the
staged milestone pause:
- `D`-only concentration threshold and counting prefactor (`ConcentrationThreshold`)
- Removable puncture regularity for conformal shrinkers (`GulliverRemovablePuncture`)
- Smooth norm-preserving extension of circle diffeomorphisms (`SmoothCircleDiskExtension`)
- Reflection double Euler characteristic and symmetric flat metric (`SmoothRiemannianDiskDouble`)
- Smooth antisymmetric Green function (`SmoothRiemannianDiskRecognition`)
- Harmonic potential on punctured discs and smooth local conformal charts (`HarmonicAnnularEnds`)
- Unconditional puncture-filling genus transfer (`AtlasGenusUnconditionalBound`)
-/

namespace LeanGeometryTests.IlmanenTheorem1Foundations

open Complex Filter Function MeasureTheory Metric Set Topology TopologicalSpace
open LeanGeometry.Ilmanen1995 TauCeti TauCeti.PDE
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Manifold

local notation "Plane" => ℝ × ℝ
local notation "P2" => EuclideanSpace ℝ (Fin 2)
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "I2" => 𝓘(ℝ, P2)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

-- 1. Uniform D-only concentration threshold and counting constant.
example (d D : ℝ) (hd : d ≤ D) :
    0 < branchedConcentrationThreshold D ∧
    0 < branchedConcentrationCountConstant D ∧
    (branchedConcentrationThreshold D) ^ 2 < Real.pi / 16 / (16 * (max d 0 + 1)) ^ 3 :=
  ⟨branchedConcentrationThreshold_pos D,
   branchedConcentrationCountConstant_pos D,
   branchedConcentrationThreshold_sq_lt d D hd⟩

-- 2. Gulliver removable puncture regularity for conformal solutions of eq. (5).
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℂ → E}
    (hcont : ContinuousOn F (Metric.ball (0 : ℂ) 1))
    (hsmooth : ContDiffOn ℝ ∞ F (Metric.ball (0 : ℂ) 1 \ {0}))
    (hnorm : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ‖fderiv ℝ F z 1‖ = ‖fderiv ℝ F z I‖)
    (horth : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ⟪fderiv ℝ F z 1, fderiv ℝ F z I⟫_ℝ = 0)
    (henergy : IntegrableOn (fun z ↦ ‖fderiv ℝ F z‖ ^ 2) (Metric.ball (0 : ℂ) (3 / 4)))
    (hpde : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
      Δ F z + (1 / 2 : ℝ) • (‖fderiv ℝ F z 1‖ ^ 2 • F z -
        ⟪F z, fderiv ℝ F z 1⟫_ℝ • fderiv ℝ F z 1 -
        ⟪F z, fderiv ℝ F z I⟫_ℝ • fderiv ℝ F z I) = 0) :
    ContDiffOn ℝ ∞ F (Metric.ball (0 : ℂ) 1) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖fderiv ℝ F z 1‖ = ‖fderiv ℝ F z I‖ ∧
      ⟪fderiv ℝ F z 1, fderiv ℝ F z I⟫_ℝ = 0) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      Δ F z + (1 / 2 : ℝ) • (‖fderiv ℝ F z 1‖ ^ 2 • F z -
        ⟪F z, fderiv ℝ F z 1⟫_ℝ • fderiv ℝ F z 1 -
        ⟪F z, fderiv ℝ F z I⟫_ℝ • fderiv ℝ F z I) = 0) :=
  gulliver_removable_puncture hcont hsmooth hnorm horth henergy hpde

-- 3. Smooth norm-preserving extension of a circle-diffeomorphism lift to `ℂ`.
example {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    {θ_lift : ℝ → ℝ}
    (hθ_smooth : ContDiff ℝ ∞ θ_lift)
    (hθ_per : ∀ t : ℝ, θ_lift (t + 2 * Real.pi) = θ_lift t + 2 * Real.pi)
    (hθ_pos : ∀ t : ℝ, 0 < deriv θ_lift t) :
    ∃ H : Diffeomorph IC IC ℂ ℂ ∞,
      (∀ z : ℂ, ‖H z‖ = ‖z‖) ∧
      (∀ z : ℂ, ‖z‖ ≤ r₁ → H z = z) ∧
      (∀ r t : ℝ, r₂ ≤ r →
        H ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) =
          (r : ℂ) * Complex.exp ((θ_lift t : ℂ) * Complex.I)) :=
  exists_smooth_circle_lift_diffeomorph_complex hr₁ h12 hθ_smooth hθ_per hθ_pos

-- 4. Reflection double Euler characteristic = 2 and symmetric flat metric existence.
example {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]
    (C : CollaredRegion M) [TauCeti.FiniteCWType ↥C.SigmaBar]
    (hSigma_euler : TauCeti.eulerChar ↥C.SigmaBar = 1) :
    TauCeti.eulerChar (DoubleE2 C) = 2 ∧ Nonempty C.SymmetricFlatMetricData :=
  ⟨DoubleE2.eulerChar_eq hSigma_euler, C.exists_symmetricFlatMetricData⟩

-- 5. Smooth antisymmetric Green function on the reflection double.
example {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]
    {C : CollaredRegion M} (S : C.SymmetricFlatMetricData) (x : DoubleE2 C) :
    greenFn S (DoubleE2.swap x) = -greenFn S x ∧
    (DoubleE2.swap x = x → greenFn S x = 0) ∧
    (x ≠ S.xPos → x ≠ S.xNeg → ContMDiffAt I2 𝓘(ℝ) ∞ (greenFn S) x) :=
  ⟨greenFn_swap S x, fun hx ↦ greenFn_eq_zero_of_swap_eq_self S hx,
   fun hp hn ↦ contMDiffAt_greenFn S hp hn⟩

-- 6. Smooth local conformal coordinate chart for any smooth surface immersion `f : ℂ → E`.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (himm : ∀ z ∈ U, Injective (fderiv ℝ f z))
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      z₀ ∈ e.source ∧
      e.source ⊆ U ∧
      e z₀ = 0 ∧
      ContDiffOn ℝ ∞ (⇑e) e.source ∧
      ContDiffOn ℝ ∞ (⇑e.symm) e.target ∧
      (∀ w ∈ e.target,
        ‖fderiv ℝ (f ∘ e.symm) w 1‖ = ‖fderiv ℝ (f ∘ e.symm) w Complex.I‖ ∧
        ⟪fderiv ℝ (f ∘ e.symm) w 1, fderiv ℝ (f ∘ e.symm) w Complex.I⟫_ℝ = 0) :=
  exists_smooth_conformal_chart_at hU hf himm hz₀

-- 7. Harmonic potential on punctured discs with constant flux `2 * π`.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : P2 → E} {c : E} {r_end A₀ : ℝ}
    (hr_end : 0 < r_end) (hA₀ : 0 ≤ A₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (ball (0 : P2) 1 \ {0}))
    (hf_imm : ∀ x ∈ ball (0 : P2) 1 \ {0}, Injective (fderiv ℝ f x))
    (hf_rad : ∀ x ∈ ball (0 : P2) 1 \ {0}, ‖f x - c‖ = r_end * ‖x‖)
    (harea : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫⁻ x in ball (0 : P2) r \ {0}, ENNReal.ofReal (pbAreaDensity f x) ≤
        ENNReal.ofReal (A₀ * r ^ 2)) :
    let a := hodgeMatrix f
    let r₀ : ℝ := 1 / 2
    let r₁ : ℝ := 1 / 4
    let K : ℕ → Set P2 := fun k ↦
      closedBall (0 : P2) (r₀ - r₁ / ((k : ℝ) + 4)) \ ball (0 : P2) (r₁ / ((k : ℝ) + 2))
    ∃ (ε_seq : ℕ → ℝ) (g_seq : ℕ → P2 → ℝ) (F_seq : ℕ → ℝ) (v : P2 → ℝ),
      (∀ n, 0 < ε_seq n ∧ ε_seq n < r₁) ∧
      Tendsto ε_seq atTop (𝓝 0) ∧
      (∀ n, 0 < F_seq n) ∧
      Tendsto F_seq atTop (𝓝 0) ∧
      (∀ n, ContDiffOn ℝ ∞ (g_seq n) (annulusOpen (ε_seq n) r₀ : Set P2)) ∧
      (∀ n, ∀ x ∈ (annulusOpen (ε_seq n) r₀ : Set P2),
        varDivGrad a (g_seq n) x = 0 ∧ 0 ≤ g_seq n x ∧ g_seq n x ≤ 1) ∧
      (∀ n, ∀ x ∈ Metric.sphere (0 : P2) (ε_seq n),
        Tendsto (g_seq n) (𝓝[(annulusOpen (ε_seq n) r₀ : Set P2)] x) (𝓝 1)) ∧
      (∀ n, ∀ x ∈ Metric.sphere (0 : P2) r₀,
        Tendsto (g_seq n) (𝓝[(annulusOpen (ε_seq n) r₀ : Set P2)] x) (𝓝 0)) ∧
      (∀ n, ∀ ρ ∈ Ioo (ε_seq n) r₀, fluxAt a (g_seq n) ρ = F_seq n) ∧
      (∀ n, ∫ x in (annulusOpen (ε_seq n) r₀ : Set P2),
        matrixBilinearForm (a x) (∇ (g_seq n) x) (∇ (g_seq n) x) = F_seq n) ∧
      ContDiffOn ℝ ∞ v (annulusOpen 0 r₀ : Set P2) ∧
      (∀ x ∈ (annulusOpen 0 r₀ : Set P2), varDivGrad a v x = 0 ∧ 0 < v x) ∧
      (∀ ρ ∈ Ioo (0 : ℝ) r₀, fluxAt a v ρ = 2 * Real.pi) ∧
      (∀ x ∈ Metric.sphere (0 : P2) r₀,
        Tendsto v (𝓝[(annulusOpen 0 r₀ : Set P2)] x) (𝓝 0)) ∧
      (∀ k, TendstoUniformlyOn (fun n x ↦ (2 * Real.pi / F_seq n) * g_seq n x) v atTop (K k) ∧
        TendstoUniformlyOn (fun n x ↦ ∇ (fun y ↦ (2 * Real.pi / F_seq n) * g_seq n y) x)
          (∇ v) atTop (K k)) :=
  exists_harmonic_potential_on_punctured_disc hr_end hA₀ hf_smooth hf_imm hf_rad harea

-- 8. Unconditional puncture-filling genus transfer.
universe uE in
example {M : Type} {E : Type uE}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F_flow : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y_bu : E} {T : ℝ}
    {m_bu : ℝ → Measure E} {k_seq t_seq : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A_tan : Set E} {θ : E → ℝ} {τ_tan : A_tan → SurfacePlane E}
    {P_tan : ℝ → E → SurfacePlane E} {d C : ℝ} {B_fn : ℝ → ℝ}
    {ε : ℝ} {Q : Set E} {G : ℕ}
    (h : HasIntegralGaussianBlowup m_bu y_bu T ν W A_tan θ τ_tan P_tan d)
    (hsel : HasGaussianBlowupSelection F_flow μ y_bu T k_seq t_seq S W (ν (-1)) Λ C B_fn)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B_fn)
    (hε : 0 < ε)
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {ι : Type uE} {φ : ι → 𝔻* → D.atlas.manifold} {c : ι → E}
    (hφ_emb : ∀ i, IsOpenEmbedding (φ i))
    (hφ_atlas :
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      ∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
        IsManifold.maximalAtlas IC ∞ D.atlas.manifold)
    (hT2_X :
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      T2Space (PunctureFilling φ))
    (hcQ : ∀ i, c i ∈ Q)
    (hc_fin : ∀ q ∈ Q, {i : ι | c i = q}.Finite)
    (hM_genus : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞)) :
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    let X := PunctureFilling φ
    let cX : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
    let pX : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
    @materialTwiceCappedGenus X _ pX ∞ (univ : Set X) ≤ (G : ℕ∞) :=
  unconditional_materialTwiceCappedGenus_punctureFilling_le
    h hsel hQ hε D hφ_emb hφ_atlas hT2_X hcQ hc_fin hM_genus

-- 9. Universe-shrinking a second-countable smooth surface to `Type 0` and genus/interior transport.
universe uM in
example (M : Type uM) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty M] :
    ∃ (M₀ : Type) (_ : TopologicalSpace M₀) (_ : T2Space M₀)
      (_ : SecondCountableTopology M₀) (_ : ChartedSpace Plane M₀)
      (_ : IsManifold IP ∞ M₀) (_ : MeasurableSpace M₀) (_ : BorelSpace M₀)
      (_ : Nonempty M₀) (e : Diffeomorph IP IP M₀ M ∞),
      Measurable e ∧ Measurable e.symm :=
  exists_type0_smooth_surface_equiv M

example {M₀ : Type} {M : Type*} [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Plane M₀]
    [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    (e : Diffeomorph IP IP M₀ M ∞) (S : CompactSmoothSubsurface M₀ ∞) {G : ℕ}
    (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞)) :
    (S.mapDiffeomorph e).carrier \ (S.mapDiffeomorph e).ambientBoundary =
      e '' (S.carrier \ S.ambientBoundary) ∧
    materialTwiceCappedGenus ∞ (univ : Set M₀) ≤ (G : ℕ∞) :=
  ⟨S.mapDiffeomorph_carrier_sdiff_ambientBoundary e,
   materialTwiceCappedGenus_le_of_diffeomorph_univ e hG⟩

-- 10. Sign trichotomy and Green-function gradient flow diffeomorphism on the double.
example {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]
    {C : CollaredRegion M} [ConnectedSpace (DoubleE2 C)]
    [TauCeti.FiniteCWType ↥C.SigmaBar] (hSigma_euler : TauCeti.eulerChar ↥C.SigmaBar = 1)
    (S : C.SymmetricFlatMetricData) :
    ((∀ x ∈ doubleHpos C, x ≠ S.xPos → x ∉ doubleFixSet C → greenFn S x < 0) ∧
     (∀ x ∈ doubleHneg C, x ≠ S.xNeg → x ∉ doubleFixSet C → 0 < greenFn S x) ∧
     (∀ x : DoubleE2 C, x ≠ S.xPos → x ≠ S.xNeg → (greenFn S x = 0 ↔ x ∈ doubleFixSet C))) ∧
    (∃ (Ω : Set (DoubleE2 C)) (ε₀ : ℝ) (hΩ_open : IsOpen Ω),
      letI : ChartedSpace ℂ ↥(Metric.ball (0 : ℂ) (Real.exp ε₀)) :=
        TopologicalSpace.Opens.instChartedSpace (s := ⟨Metric.ball (0 : ℂ) (Real.exp ε₀), isOpen_ball⟩)
      letI : ChartedSpace E2 ↥Ω :=
        TopologicalSpace.Opens.instChartedSpace (s := ⟨Ω, hΩ_open⟩)
      ∃ (Ψ : Diffeomorph IC I2 ↥(Metric.ball (0 : ℂ) (Real.exp ε₀)) ↥Ω ∞),
      0 < ε₀ ∧
      doubleHpos C ⊆ Ω ∧
      S.xNeg ∉ Ω ∧
      S.xPos ∈ Ω ∧
      (Ψ ⟨0, mem_ball_self (Real.exp_pos ε₀)⟩).val = S.xPos ∧
      (∀ x : ↥Ω, x.val ≠ S.xPos → ‖(Ψ.symm x).val‖ = Real.exp (greenFn S x.val)) ∧
      (∀ x : ↥Ω, ‖(Ψ.symm x).val‖ = 1 ↔ x.val ∈ doubleFixSet C) ∧
      (∀ x : ↥Ω, ‖(Ψ.symm x).val‖ < 1 ↔ x.val ∈ doubleHpos C \ doubleFixSet C)) :=
  ⟨greenFn_sign_trichotomy hSigma_euler S, exists_greenFn_flow_diffeomorph hSigma_euler S⟩

-- 11. Smooth Riemannian disk recognition agreeing on the outer collar (complex and plane forms).
example {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]
    (C : CollaredRegion M) [TauCeti.FiniteCWType ↥C.SigmaBar]
    (hSigma_euler : TauCeti.eulerChar ↥C.SigmaBar = 1) :
    (letI : ChartedSpace ℂ ↥(Metric.ball (0 : ℂ) (9 / 4)) :=
      TopologicalSpace.Opens.instChartedSpace (s := ⟨Metric.ball (0 : ℂ) (9 / 4), Metric.isOpen_ball⟩)
    ∃ Φ : Diffeomorph IP IC ↥C.U ↥(Metric.ball (0 : ℂ) (9 / 4)) ∞,
      ∀ (w : ℂ) (hw : 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4),
        (Φ ⟨C.ψ w, C.hψ_maps ⟨by linarith [hw.1], hw.2⟩⟩).val = w) ∧
    (let hD_open : IsOpen {p : Plane | ‖Complex.equivRealProdCLM.symm p‖ < 9 / 4} :=
      isOpen_lt (continuous_norm.comp Complex.equivRealProdCLM.symm.continuous) continuous_const
    letI : ChartedSpace Plane ↥{p : Plane | ‖Complex.equivRealProdCLM.symm p‖ < 9 / 4} :=
      TopologicalSpace.Opens.instChartedSpace (s := ⟨{p : Plane | ‖Complex.equivRealProdCLM.symm p‖ < 9 / 4}, hD_open⟩)
    ∃ Φ : Diffeomorph IP IP ↥C.U ↥{p : Plane | ‖Complex.equivRealProdCLM.symm p‖ < 9 / 4} ∞,
      ∀ (w : ℂ) (hw : 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4),
        (Φ ⟨C.ψ w, C.hψ_maps ⟨by linarith [hw.1], hw.2⟩⟩).val = Complex.equivRealProdCLM w) :=
  ⟨C.exists_diffeomorph_ball_complex_agreeing_on_outerCollar hSigma_euler,
   C.exists_diffeomorph_ball_plane_agreeing_on_outerCollar hSigma_euler⟩

-- 12. Global conformal uniformization on a punctured disc end.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : P2 → E} {c : E} {r_end A₀ : ℝ}
    (hr_end : 0 < r_end) (hA₀ : 0 ≤ A₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (ball (0 : P2) 1 \ {0}))
    (hf_imm : ∀ x ∈ ball (0 : P2) 1 \ {0}, Injective (fderiv ℝ f x))
    (hf_rad : ∀ x ∈ ball (0 : P2) 1 \ {0}, ‖f x - c‖ = r_end * ‖x‖)
    (harea : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫⁻ x in ball (0 : P2) r \ {0}, ENNReal.ofReal (pbAreaDensity f x) ≤
        ENNReal.ofReal (A₀ * r ^ 2)) :
    let r₀ : ℝ := 1 / 2
    let punctured : Set ℂ := ball (0 : ℂ) 1 \ {0}
    ∃ (v : P2 → ℝ) (Ψ : ℂ → P2),
      ContDiffOn ℝ ∞ v (annulusOpen 0 r₀ : Set P2) ∧
      (∀ x ∈ (annulusOpen 0 r₀ : Set P2), 0 < v x) ∧
      ContDiffOn ℝ ∞ Ψ punctured ∧
      BijOn Ψ punctured (annulusOpen 0 r₀ : Set P2) ∧
      (∀ w ∈ punctured, Bijective (fderiv ℝ Ψ w)) ∧
      (∀ w ∈ punctured, ‖w‖ = Real.exp (-v (Ψ w))) ∧
      ContDiffOn ℝ ∞ (f ∘ Ψ) punctured ∧
      (∀ w ∈ punctured,
        ‖fderiv ℝ (f ∘ Ψ) w 1‖ = ‖fderiv ℝ (f ∘ Ψ) w Complex.I‖ ∧
        ⟪fderiv ℝ (f ∘ Ψ) w 1, fderiv ℝ (f ∘ Ψ) w Complex.I⟫_ℝ = 0 ∧
        Injective (fderiv ℝ (f ∘ Ψ) w)) ∧
      IntegrableOn (fun w : ℂ ↦ ‖fderiv ℝ (f ∘ Ψ) w‖ ^ 2) (ball (0 : ℂ) (3 / 4)) ∧
      Tendsto (f ∘ Ψ) (𝓝[≠] 0) (𝓝 c) ∧
      Tendsto Ψ (𝓝[≠] 0) (𝓝 0) ∧
      (∀ ρ_in ∈ Ioo (0 : ℝ) r₀, ∃ ρ_out ∈ Ioo (0 : ℝ) 1,
        ∀ w ∈ punctured, ‖Ψ w‖ ≤ ρ_in → ‖w‖ ≤ ρ_out) :=
  exists_conformal_uniformization_on_punctured_disc hr_end hA₀ hf_smooth hf_imm hf_rad harea

-- 13. Non-vacuity witness for false branch points (`z ↦ (z², 0)` at `0`).
example :
    let f : Plane → EuclideanSpace ℝ (Fin 3) :=
      fun p ↦ WithLp.toLp 2 ![p.1 ^ 2 - p.2 ^ 2, 2 * p.1 * p.2, 0]
    IsBranchPoint f (0, 0) ∧ IsFalseBranchPoint f (0, 0) ∧ ¬ IsTrueBranchPoint f (0, 0) :=
  let h := isFalseBranchPoint_complexSq_zero
  ⟨h.1, h, fun ht ↦ ht.2 h.2⟩

-- 14. Global conformal puncture-filling branched shrinker (eq. (5), branch locus, Theorem 1(ii)).
universe uM uE in
example {M : Type uM} {E : Type uE}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y_bu : E} {T : ℝ}
    {m_bu : ℝ → Measure E} {k_seq t_seq : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A_tan : Set E} {θ : E → ℝ} {τ_tan : A_tan → SurfacePlane E}
    {P_tan : ℝ → E → SurfacePlane E} {d C : ℝ} {B_fn : ℝ → ℝ}
    {Q : Set E} {ε : ℝ}
    (h : HasIntegralGaussianBlowup m_bu y_bu T ν W A_tan θ τ_tan P_tan d)
    (hsel : HasGaussianBlowupSelection F μ y_bu T k_seq t_seq S W (ν (-1)) Λ C B_fn)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B_fn)
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q) :
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    letI : ChartedSpace Plane D.atlas.manifold :=
      @chartedSpacePlaneOfComplex D.atlas.manifold _ (atlasChartedSpaceComplex D.atlas)
    ∃ (ι : Type uE) (φ : ι → 𝔻* → D.atlas.manifold) (c : ι → E)
      (hφ_emb : ∀ i, IsOpenEmbedding (φ i)),
      let X := PunctureFilling φ
      letI : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
      letI : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ (PunctureFilling.chartedSpace hφ_emb)
      let θ_map : X → E := PunctureFilling.extend D.atlas.immersion c
      (∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
        IsManifold.maximalAtlas IC ∞ D.atlas.manifold) ∧
      T2Space X ∧
      SecondCountableTopology X ∧
      IsManifold IC ∞ X ∧
      IsManifold IP ∞ X ∧
      (∀ i, c i ∈ Q) ∧
      (Q ⊆ range c) ∧
      (∀ q ∈ Q, {i : ι | c i = q}.Finite) ∧
      ContMDiff IC 𝓘(ℝ, E) ∞ θ_map ∧
      ContMDiff IP 𝓘(ℝ, E) ∞ θ_map ∧
      IsProperMap θ_map ∧
      range θ_map = (ν (-1)).support ∧
      θ_map ⁻¹' Q = range (PunctureFilling.center φ) ∧
      IsClosed (θ_map ⁻¹' Q) ∧
      IsDiscrete (θ_map ⁻¹' Q) ∧
      (∀ x : X, ∃ e ∈ IsManifold.maximalAtlas IC ∞ X,
        x ∈ e.source ∧
        ContDiffOn ℝ ∞ (θ_map ∘ e.symm) e.target ∧
        (∀ w ∈ e.target,
          ‖fderiv ℝ (θ_map ∘ e.symm) w 1‖ = ‖fderiv ℝ (θ_map ∘ e.symm) w Complex.I‖ ∧
          ⟪fderiv ℝ (θ_map ∘ e.symm) w 1, fderiv ℝ (θ_map ∘ e.symm) w Complex.I⟫_ℝ = 0 ∧
          Δ (θ_map ∘ e.symm) w + (1 / 2 : ℝ) •
            (‖fderiv ℝ (θ_map ∘ e.symm) w 1‖ ^ 2 • (θ_map ∘ e.symm) w -
              ⟪(θ_map ∘ e.symm) w, fderiv ℝ (θ_map ∘ e.symm) w 1⟫_ℝ •
                fderiv ℝ (θ_map ∘ e.symm) w 1 -
              ⟪(θ_map ∘ e.symm) w, fderiv ℝ (θ_map ∘ e.symm) w Complex.I⟫_ℝ •
                fderiv ℝ (θ_map ∘ e.symm) w Complex.I) = 0)) ∧
      (∀ x ∈ (univ : Set X) \ (θ_map ⁻¹' Q),
        Injective (mfderiv IP 𝓘(ℝ, E) θ_map x) ∧ Injective (mfderiv IC 𝓘(ℝ, E) θ_map x)) ∧
      branchLocus θ_map ⊆ θ_map ⁻¹' Q ∧
      IsClosed (branchLocus θ_map) ∧
      IsDiscrete (branchLocus θ_map) ∧
      θ_map '' branchLocus θ_map ⊆ Q ∧
      (∀ x : X, IsBranchPoint θ_map x ↔ IsFalseBranchPoint θ_map x ∨ IsTrueBranchPoint θ_map x) ∧
      (∀ x : X, ¬ (IsFalseBranchPoint θ_map x ∧ IsTrueBranchPoint θ_map x)) ∧
      θ_map '' {x : X | IsFalseBranchPoint θ_map x} ⊆ Q ∧
      θ_map '' {x : X | IsTrueBranchPoint θ_map x} ⊆ Q ∧
      (∀ z ∈ (ν (-1)).support \ Q,
        (θ_map ⁻¹' {z}).Finite ∧ (Nat.card (θ_map ⁻¹' {z}) : ℝ) = θ z) ∧
      (∀ s < 0, (ν s).support = range (fun x : X ↦ Real.sqrt (-s) • θ_map x)) ∧
      (∀ (U : Set E) (_ : IsOpen U), U ⊆ Qᶜ →
        ∃ (hV₁ : IsOpen (D.atlas.immersion ⁻¹' U)) (hV₂ : IsOpen (θ_map ⁻¹' U)),
          letI : ChartedSpace Plane ↥(D.atlas.immersion ⁻¹' U) :=
            TopologicalSpace.Opens.instChartedSpace (s := ⟨D.atlas.immersion ⁻¹' U, hV₁⟩)
          letI : ChartedSpace Plane ↥(θ_map ⁻¹' U) :=
            TopologicalSpace.Opens.instChartedSpace (s := ⟨θ_map ⁻¹' U, hV₂⟩)
          Nonempty (Diffeomorph IP IP ↥(D.atlas.immersion ⁻¹' U) ↥(θ_map ⁻¹' U) ∞)) :=
  exists_conformal_punctureFilling_branched_shrinker h hsel hQ D

-- `assert_no_sorry` checks on all public foundation endpoints.
assert_no_sorry LeanGeometry.Ilmanen1995.branchedConcentrationThreshold
assert_no_sorry LeanGeometry.Ilmanen1995.branchedConcentrationCountConstant
assert_no_sorry LeanGeometry.Ilmanen1995.branchedConcentrationThreshold_pos
assert_no_sorry LeanGeometry.Ilmanen1995.branchedConcentrationCountConstant_pos
assert_no_sorry LeanGeometry.Ilmanen1995.branchedConcentrationThreshold_sq_lt
assert_no_sorry LeanGeometry.Ilmanen1995.gulliver_removable_puncture
assert_no_sorry LeanGeometry.Ilmanen1995.exists_smooth_circle_lift_diffeomorph_complex
assert_no_sorry LeanGeometry.Ilmanen1995.restrictDiffeomorphBall
assert_no_sorry LeanGeometry.Ilmanen1995.exists_smooth_lift_of_circle_map
assert_no_sorry LeanGeometry.Ilmanen1995.exists_smooth_circle_lift_diffeomorph_plane
assert_no_sorry LeanGeometry.Ilmanen1995.DoubleE2.eulerChar_eq
assert_no_sorry LeanGeometry.Ilmanen1995.CollaredRegion.exists_symmetricFlatMetricData
assert_no_sorry LeanGeometry.Ilmanen1995.isContMDiffRiemannianBundle_double
assert_no_sorry LeanGeometry.Ilmanen1995.greenFn_swap
assert_no_sorry LeanGeometry.Ilmanen1995.greenFn_eq_zero_of_swap_eq_self
assert_no_sorry LeanGeometry.Ilmanen1995.contMDiffAt_greenFn
assert_no_sorry LeanGeometry.Ilmanen1995.exists_harmonic_potential_on_punctured_disc
assert_no_sorry LeanGeometry.Ilmanen1995.exists_smooth_isothermal_chart_at
assert_no_sorry LeanGeometry.Ilmanen1995.exists_smooth_conformal_chart_at
assert_no_sorry LeanGeometry.Ilmanen1995.unconditional_materialTwiceCappedGenus_punctureFilling_le
assert_no_sorry LeanGeometry.Ilmanen1995.exists_type0_smooth_surface_equiv
assert_no_sorry LeanGeometry.Ilmanen1995.CompactSmoothSubsurface.mapDiffeomorph_carrier_sdiff_ambientBoundary
assert_no_sorry LeanGeometry.Ilmanen1995.materialTwiceCappedGenus_le_of_diffeomorph_univ
assert_no_sorry LeanGeometry.Ilmanen1995.HasGaussianBlowupSelection.pullback
assert_no_sorry LeanGeometry.Ilmanen1995.greenFn_sign_trichotomy
assert_no_sorry LeanGeometry.Ilmanen1995.exists_greenFn_flow_diffeomorph
assert_no_sorry LeanGeometry.Ilmanen1995.CollaredRegion.exists_diffeomorph_ball_complex_agreeing_on_outerCollar
assert_no_sorry LeanGeometry.Ilmanen1995.CollaredRegion.exists_diffeomorph_ball_plane_agreeing_on_outerCollar
assert_no_sorry LeanGeometry.Ilmanen1995.polarHarmonicConj
assert_no_sorry LeanGeometry.Ilmanen1995.harmonicConjExp
assert_no_sorry LeanGeometry.Ilmanen1995.exists_harmonic_conjugate_exp
assert_no_sorry LeanGeometry.Ilmanen1995.exists_conformal_uniformization_on_punctured_disc
assert_no_sorry LeanGeometry.Ilmanen1995.exists_conformal_punctured_disc_ends
assert_no_sorry LeanGeometry.Ilmanen1995.IsBranchPoint
assert_no_sorry LeanGeometry.Ilmanen1995.branchLocus
assert_no_sorry LeanGeometry.Ilmanen1995.IsLocallySmoothImageAt
assert_no_sorry LeanGeometry.Ilmanen1995.IsFalseBranchPoint
assert_no_sorry LeanGeometry.Ilmanen1995.IsTrueBranchPoint
assert_no_sorry LeanGeometry.Ilmanen1995.isFalseBranchPoint_complexSq_zero
assert_no_sorry LeanGeometry.Ilmanen1995.exists_conformal_punctureFilling_branched_shrinker

end LeanGeometryTests.IlmanenTheorem1Foundations
