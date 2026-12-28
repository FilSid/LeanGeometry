module

public import LeanGeometry.Bridges.Kahler.PrimitiveNormalized
public import LeanGeometry.Bridges.Kahler.PrimitiveCutoff
public import LeanGeometry.Geometry.Kahler.PrimitiveEstimate

/-! # Vanishing first mixed mass over a proper holomorphic submersion

After subtracting the trace of the weak base Hessian, the first
mixed coefficient tends to zero in mass over every compact subset
of the base. The hypotheses on the vertical measures are common
pushforwards. The test terms and their integrability are derived
from the weak line identities and the smooth transgression.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix MeasureTheory Filter Set TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Distributions Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "q" => euclideanModelEquiv d
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Local vanishing of the first mixed coefficient after subtracting
the limiting base trace. The scalar nonnegativity hypothesis is exactly
what the semidefinite Schur complement gives in a product frame. -/
theorem tendsto_horizontal_trace_mass (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d)
    (S T : Finset (Fin n)) (hS : S.card = d - 1) (hT : T.card = d)
    (u : X → V(d))
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z))
    (B : Opens E) (hproper : ∀ K : Set E, IsCompact K → K ⊆ B → IsCompact ((q ∘ u) ⁻¹' K))
    (b : E → ℝ) (β : E → Matrix (Fin d) (Fin d) ℂ)
    (hb : LocallyIntegrableOn b B MeasureTheory.volume)
    (hβ : ∀ v : V(d), let L := fun x ↦ 2 * (star v ⬝ᵥ (β x *ᵥ v)).re
      LocallyIntegrableOn L B MeasureTheory.volume ∧ ∀ η : 𝓓(B, ℝ),
        (∫ x, weakLevi η (q v) x * b x) = ∫ x, η x * L x)
    {ι : Type*} {l : Filter ι} (ε : ι → ℝ) (hε : ∀ j, 0 < ε j) (ht : Tendsto ε l (𝓝 0))
    (p : ι → FunR) (hp : ∀ j, IsPositiveForm (ε j • w + ddC n X (p j)))
    (hU : TendstoLocallyUniformly (fun j x ↦ p j x) (b ∘ q ∘ u) l)
    (c : ℝ) {K : Set E} (hK : IsCompact K) (hKB : K ⊆ B) :
    let π := q ∘ u
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    let A := fun j (s : ℝ) ↦ ε j • w + s • ddC n X (p j)
    let G := fun j x ↦ (ε j ^ r)⁻¹ * horizontalMixedDensity w Q (A j 1) S x
    let W := fun j s x ↦ (ε j ^ r)⁻¹ * horizontalMixedDensity w Q (A j s) T x
    let m := fun j x ↦ G j x - W j 1 x * (β (π x)).trace.re
    (letI : MeasurableSpace X := borel X
     ∀ j, ∀ s ∈ Ioc (0 : ℝ) 1, (μ(w,hw).withDensity (fun x ↦ ENNReal.ofReal (W j s x))).map π =
      ENNReal.ofReal c • (MeasureTheory.volume.restrict (B : Set E))) →
      (∀ j, ∀ᵐ x ∂μ(w,hw), 0 ≤ m j x) →
      Tendsto (fun j ↦ ∫⁻ x in π ⁻¹' K, ENNReal.ofReal (m j x) ∂μ(w,hw)) l (𝓝 0) := by
  intro π Q A G W m hpush hm
  obtain ⟨η,hη,hηK⟩ := exists_testFunction_ge_one hK hKB
  have hc := hproper _ η.hasCompactSupport η.tsupport_subset
  obtain ⟨hψ,hψ₀,hi,hj,he⟩ := integral_trace_weakLevi_restrict B β b hb hβ η c
  have hπ : Measurable π := by
    refine ((euclideanModelEquiv d).continuous.comp (f := u) ?_).measurable
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    let e := achart V(n) x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    refine ((hu e _ (e.val.map_source hx)).continuousAt.comp (e.val.continuousAt hx)).congr ?_
    filter_upwards [e.val.open_source.mem_nhds hx] with y hy
    exact congrArg u (e.val.left_inv hy)
  have hQ (e : Chart n X) (z : V(n)) (hz : z ∈ e.val.target) :
      (metricMatrix Q e z).PosSemidef := by
    unfold Q
    rw [metricMatrix_flat_pullback u hu e hz]
    exact posSemidef_conjTranspose_mul_self _
  have hw₀ (j : ι) (s : ℝ) (hs' : s ∈ Ioc (0 : ℝ) 1) :
      AEMeasurable (W j s) μ(w,hw) ∧ ∀ᵐ x ∂μ(w,hw), 0 ≤ W j s x := by
    have ha : IsPositiveForm (A j s) := by
      rcases hs'.2.eq_or_lt with rfl|hl
      · simpa only [A,one_smul] using hp j
      exact (hw.smul (hε j)).positive_segment (hp j) ⟨hs'.1,hl⟩
    obtain ⟨h₁,h₂⟩ := hw.horizontalMixedDensity_nonneg Q _ hQ ha T
    exact ⟨(continuous_const.mul h₁).aemeasurable,
      Eventually.of_forall fun x ↦ mul_nonneg (inv_nonneg.mpr (pow_nonneg (hε j).le _)) (h₂ x)⟩
  have hnorm (j : ι) := hw.exists_normalized_transgression σ hd S T hS hT u hu hs η hc (hε j) (p j) (hp j)
  choose s h₁ h₂ using fun j ↦ (hnorm j).2
  have h₃ (j : ι) : s j ∈ Ioc (0 : ℝ) 1 := ⟨(h₁ j).1,(h₁ j).2.le⟩
  have h₄ : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos,le_rfl⟩
  have hconv : TendstoUniformlyOn (fun j x ↦ p j x - b (π x)) 0 l (π ⁻¹' tsupport η) := by
    have h := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc).mp
      hU.tendstoLocallyUniformlyOn
    refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ ↦ ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ hδ] with j hj'
    intro x hx
    rw [Pi.zero_apply,dist_zero_left,← dist_eq_norm,dist_comm]
    exact hj' x hx
  exact tendsto_lintegral_of_trace_test (G := G) (V := fun j ↦ W j 1)
    (W := fun j ↦ W j (s j)) (θ := fun y ↦ (β y).trace.re)
    (U := fun j x ↦ p j x) (m := m)
    (a := ∫ x, η (π x) * horizontalMixedDensity w Q w S x ∂μ(w,hw))
    hπ hK.measurableSet hη hηK hψ hψ₀ hi hj he
    (fun j ↦ (hw₀ j 1 h₄).1) (fun j ↦ (hw₀ j 1 h₄).2) (fun j ↦ hpush j 1 h₄)
    (fun j ↦ (hw₀ j _ (h₃ j)).1) (fun j ↦ (hw₀ j _ (h₃ j)).2) (fun j ↦ hpush j _ (h₃ j))
    hconv ht (fun j ↦ (hnorm j).1) (fun j ↦ (h₂ j).1) (fun j ↦ (h₂ j).2)
    (fun j ↦ (hm j).mono fun _ hx ↦ ⟨hx,rfl⟩)

end LeanGeometry.Kahler.IsPositiveForm
