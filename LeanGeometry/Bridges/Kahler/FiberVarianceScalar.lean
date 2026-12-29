module

public import LeanGeometry.Bridges.Kahler.FiberVarianceScalarCoordinates
public import LeanGeometry.Bridges.Kahler.ConeVolume
import LeanGeometry.Bridges.Kahler.FiberVarianceCurvatureEstimate
import LeanGeometry.Geometry.Kahler.ScalarOrbit

/-! # The scalar score variance on a shrinker fiber

The complex-coordinate cost is half the real Ricci pairing on the ambient
gradient. The argument applies to a holomorphic map from the fiber whenever
the Ricci form of the supplied density pulls back along that map.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Matrix Complex Filter Set MeasureTheory
open scoped ContDiff Manifold ComplexOrder ComplexConjugate Topology
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

section Pullback

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace V(d) Z]
    [IsManifold I(d) ω Z] [CompactSpace Z] [T2Space Z] [PreconnectedSpace Z]
    {W : ↥(closedForms d Z)}

private local instance : MeasurableSpace Z := borel Z
private local instance : BorelSpace Z := ⟨rfl⟩

local notation "FunC" => C^∞⟮𝓘(ℝ, V(d)), Z; 𝓘(ℝ, ℂ), ℂ⟯

/-- A holomorphic pullback of the scalar score has variance bounded
by half the ambient real Ricci energy of the potential gradient. -/
theorem variance_le_scalar_pullback (hs : IsKahlerRicciShrinker w φ a)
    (hw : IsPositiveForm W) (Ω : PositiveVolume d Z) {j : Z → X}
    (hj : ContMDiff I(d) I(n) ω j) (b : ℝ)
    (hR : ∀ (g : Chart n X) z, z ∈ g.val.target →
      ∀ v, 0 ≤ hs.positive.ricci.val g z ![v, I • v])
    (hRic : ∀ x : Z, let e := achart V(d) x
      let g := achart V(n) (j x)
      let D := fderiv ℂ (fun t ↦ g.val (j (e.val.symm t))) (e.val x)
      ∀ u v : V(d), (ricciVolume Ω).val e (e.val x) ![u,v] =
        hs.positive.ricci.val g (g.val (j x)) ![D u,D v]) :
    let μ := hw.measureOfVolume Ω
    let S (x : Z) := hs.positive.scalar (j x) - b
    let R (x : Z) :=
      let g := achart V(n) (j x)
      let Q := hs.positive.chartGradient φ g (g.val (j x))
      hs.positive.ricci.val g (g.val (j x)) ![Q, I • Q]
    (∫ x, (S x - (∫ y, S y ∂μ) / μ.real univ) ^ 2 ∂μ) ≤ (1 / 2) * ∫ x, R x ∂μ := by
  intro μ S R
  let e (x : Z) := achart V(d) x
  let g (x : Z) := achart V(n) (j x)
  let z (x : Z) := (e x).val x
  let y (x : Z) := (g x).val (j x)
  let F (x : Z) (t : V(d)) := (g x).val (j ((e x).val.symm t))
  let J (x : Z) := LinearMap.toMatrix' (fderiv ℂ (F x) (z x)).toLinearMap
  let M (x : Z) := metricMatrix hs.positive.ricci (g x) (y x)
  let Q (x : Z) := hs.positive.chartGradient φ (g x) (y x)
  have hx (x : Z) : x ∈ (e x).val.source := mem_chart_source _ _
  have hy (x : Z) : j x ∈ (g x).val.source := mem_chart_source _ _
  have hzt (x : Z) : z x ∈ (e x).val.target := (e x).val.map_source (hx x)
  have hyt (x : Z) : y x ∈ (g x).val.target := (g x).val.map_source (hy x)
  have hF (x : Z) : ContDiffAt ℂ ω (F x) (z x) := by
    have h := ((contMDiffAt_iff_of_mem_source (hx x) (hy x)).mp (hj x)).2
    rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h
    exact h
  have hFval (x : Z) : F x (z x) = y x := by
    change (g x).val (j ((e x).val.symm ((e x).val x))) = _
    rw [(e x).val.left_inv (hx x)]
  have hj' : ContMDiff 𝓘(ℝ, V(d)) 𝓘(ℝ, V(n)) ∞ j := by
    let : IsManifold 𝓘(ℝ, V(d)) ∞ Z := real_smooth_manifold
    let : IsManifold 𝓘(ℝ, V(n)) ∞ X := real_smooth_manifold
    intro x
    rw [contMDiffAt_iff_of_mem_source (hx x) (hy x), ModelWithCorners.range_eq_univ,
      contDiffWithinAt_univ]
    exact ⟨(hj x).continuousAt, ((hF x).of_le (m := ∞) (by simp)).restrict_scalars ℝ⟩
  let s : FunC := ⟨fun x ↦ (S x : ℂ), ofRealCLM.contDiff.comp_contMDiff
    ((hs.contMDiff_scalar.comp hj').sub contMDiff_const)⟩
  have hp (x : Z) : (M x).PosSemidef := by
    have hh := metricMatrix_isHermitian hs.positive.ricci (g x) (hyt x)
    refine PosSemidef.of_dotProduct_mulVec_nonneg hh fun v ↦ Complex.nonneg_iff.mpr ⟨?_, ?_⟩
    · have h := hR (g x) (y x) (hyt x) v
      rw [metricMatrix_eval_mul_I _ _ (hyt x)] at h
      exact (mul_nonneg_iff_of_pos_left zero_lt_two).mp h
    · exact (Complex.conj_eq_iff_im.mp (star_hermitian_pairing hh v v)).symm
  have hRic' (x : Z) :
      metricMatrix (ricciVolume Ω) (e x) (z x) = (J x)ᴴ * M x * J x :=
    metricMatrix_eq_of_pullback_eval (ricciVolume Ω) hs.positive.ricci
      (e x) (g x) (hyt x) (fderiv ℂ (F x) (z x)) (hRic x)
  have hS (x : Z) :
      barCoeffs (s ∘ (e x).val.symm) (z x) = (J x)ᴴ *ᵥ (M x *ᵥ Q x) := by
    have hy' : F x (z x) ∈ (g x).val.target := hFval x ▸ hyt x
    have hsrc : j ((e x).val.symm (z x)) ∈ (g x).val.source := by
      change j ((e x).val.symm ((e x).val x)) ∈ _
      rw [(e x).val.left_inv (hx x)]
      exact hy x
    let T (t : V(d)) := ((hs.positive.scalar ((g x).val.symm (F x t)) - b : ℝ) : ℂ)
    have hc : ContinuousAt (j ∘ (e x).val.symm) (z x) :=
      hj.continuous.continuousAt.comp ((e x).val.continuousAt_symm (hzt x))
    have hgerm : (s : Z → ℂ) ∘ (e x).val.symm =ᶠ[𝓝 (z x)] T := by
      filter_upwards [hc.eventually ((g x).val.open_source.eventually_mem hsrc)] with t ht
      change j ((e x).val.symm t) ∈ (g x).val.source at ht
      change ((hs.positive.scalar (j ((e x).val.symm t)) - b : ℝ) : ℂ) = T t
      simp only [T, F, (g x).val.left_inv ht]
    have hbar : barCoeffs (s ∘ (e x).val.symm) (z x) = barCoeffs T (z x) := by
      funext i
      simp only [barCoeffs, wirtingerBar, hgerm.fderiv_eq (𝕜 := ℝ)]
    rw [hbar]
    have h := hs.barCoeffs_scalar_comp (g x) hy' ((hF x).differentiableAt (by simp)) b
    dsimp only at h
    rw [hFval x] at h
    exact h
  obtain ⟨_, r, hr, hre, _⟩ := hs.scalar_orbit
  have hcont : Continuous R := by
    apply (hr.comp hj.continuous).congr
    intro x
    have h := hre (g x) (y x) (hyt x)
    dsimp only at h
    change r ((g x).val.symm ((g x).val (j x))) = R x at h
    rwa [(g x).val.left_inv (hy x)] at h
  have hC (x : Z) : (star (Q x) ⬝ᵥ (M x *ᵥ Q x)).re = (1 / 2) * R x := by
    have h := metricMatrix_eval_mul_I hs.positive.ricci (g x) (hyt x) (Q x) (Q x)
    change R x = 2 * (star (Q x) ⬝ᵥ (M x *ᵥ Q x)).re at h
    linarith only [h]
  let := hw.measureOfVolume_finite Ω
  have hInt : Integrable (fun x ↦ (star (Q x) ⬝ᵥ (M x *ᵥ Q x)).re) μ :=
    ((continuous_const.mul hcont).congr (fun x ↦ (hC x).symm)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hv := hw.variance_le_of_ambient_curvature_pullback Ω s M J Q hInt hp hRic' hS
  change (∫ x, ‖(S x : ℂ) - (∫ y, (S y : ℂ) ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤
    ∫ x, (star (Q x) ⬝ᵥ (M x *ᵥ Q x)).re ∂μ at hv
  simpa only [integral_complex_ofReal, ← Complex.ofReal_div, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, hC, integral_const_mul] using hv

end Pullback

section Fiber

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace V(m) Y]
    {f : X → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}
variable [ChartedSpace V(d) {p // f p = y}] [IsManifold I(d) ω {p // f p = y}]
    [CompactSpace {p // f p = y}] [PreconnectedSpace {p // f p = y}]

private local instance : MeasurableSpace {p : X // f p = y} := borel _

/-- The variance estimate on an adapted fiber uses the full density
induced from the ambient shrinker volume. -/
theorem variance_le_scalar_fiber (hs : IsKahlerRicciShrinker w φ a)
    (A : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val) (b : ℝ)
    (hR : ∀ (g : Chart n X) z, z ∈ g.val.target →
      ∀ v, 0 ≤ hs.positive.ricci.val g z ![v, I • v]) :
    let hw := shrinker_fiberMetric_positive hs A hA
    let Ω := inducedFiberVolume hs.positive.volume A hA
    let μ := hw.measureOfVolume Ω
    let S (x : {p // f p = y}) := hs.positive.scalar x.val - b
    let R (x : {p // f p = y}) :=
      let g := achart V(n) x.val
      let Q := hs.positive.chartGradient φ g (g.val x.val)
      hs.positive.ricci.val g (g.val x.val) ![Q, I • Q]
    (∫ x, (S x - (∫ y, S y ∂μ) / μ.real univ) ^ 2 ∂μ) ≤ (1 / 2) * ∫ x, R x ∂μ := by
  intro hw Ω μ S R
  have hj : ContMDiff I(d) I(n) ω (Subtype.val : {p // f p = y} → X) := by
    intro x
    let e := achart V(d) x
    let g := achart V(n) x.val
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have hg : x.val ∈ g.val.source := mem_chart_source _ _
    have hg' : (e.val.symm (e.val x)).val ∈ g.val.source := by
      rwa [e.val.left_inv hx]
    have hF := (fiber_inclusion_chart (A e) e.val (hA e) g (e.val.map_source hx) hg').1
    rw [contMDiffAt_iff_of_mem_source hx hg, ModelWithCorners.range_eq_univ,
      contDiffWithinAt_univ]
    exact ⟨continuous_subtype_val.continuousAt, hF⟩
  refine hs.variance_le_scalar_pullback hw Ω hj b hR ?_
  intro x
  let e := achart V(d) x
  let g := achart V(n) x.val
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hg : (e.val.symm (e.val x)).val ∈ g.val.source := by
    rw [e.val.left_inv hx]
    exact mem_chart_source _ _
  dsimp only
  intro u v
  have h := ricciVolume_inducedFiber_apply hs.positive.volume A hA e g (e.val.map_source hx) hg u v
  rw [e.val.left_inv hx] at h
  exact h

end Fiber
end LeanGeometry.Kahler.IsKahlerRicciShrinker
