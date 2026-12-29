module

public import LeanGeometry.Bridges.Kahler.FiberVarianceScalar
public import LeanGeometry.Bridges.Kahler.FiberVarianceTransportVolume
import LeanGeometry.Bridges.Kahler.FiberVarianceTransportMeasure
import Mathlib.Tactic.Linarith

/-! # The time-slice variance on the original fiber

The scalar transport weights the initial induced measure. Its weighted
variance is the unweighted variance for the full induced time-slice
density, whose Ricci form pulls back along the moving fiber map.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Complex Set Filter MeasureTheory
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))

variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V(n) X] [ChartedSpace V(m) Y] [IsManifold I(n) ω X]
    [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
    {f : X → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}
    [ChartedSpace V(d) {p // f p = y}] [IsManifold I(d) ω {p // f p = y}]
    [CompactSpace {p // f p = y}] [PreconnectedSpace {p // f p = y}]

private local instance : MeasurableSpace {p : X // f p = y} := borel _
private local instance : BorelSpace {p : X // f p = y} := ⟨rfl⟩

/-- The transported scalar score satisfies the real variance inequality
on a compact adapted fiber at every finite time. -/
theorem variance_le_scalarTransport_fiber (hs : IsKahlerRicciShrinker w φ a)
    (A : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val)
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn φ (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (hR : ∀ (g : Chart n X) z, z ∈ g.val.target →
      ∀ v, 0 ≤ hs.positive.ricci.val g z ![v, I • v]) (t : ℝ) :
    let hw := shrinker_fiberMetric_positive hs A hA
    let Ω := inducedFiberVolume hs.positive.volume A hA
    let μ := hw.measureOfVolume Ω
    let ρ (x : {p // f p = y}) := hs.positive.scalarTransport Φ (a * d) t x.val
    let S (x : {p // f p = y}) := hs.positive.scalar (Φ t x.val) - a * d
    let R (x : {p // f p = y}) :=
      let z := Φ t x.val
      let g := achart V(n) z
      let Q := hs.positive.chartGradient φ g (g.val z)
      hs.positive.ricci.val g (g.val z) ![Q, I • Q]
    let s := (∫ x, S x * ρ x ∂μ) / (∫ x, ρ x ∂μ)
    2 * (∫ x, (S x - s) ^ 2 * ρ x ∂μ) ≤ ∫ x, R x * ρ x ∂μ := by
  intro hw Ω μ ρ S R s
  obtain ⟨hΦ, p, hp, hΦRic⟩ := hs.positive.exists_scalarTransport_volume hs.equation Φ hγ hreg d t
  have hι : ContMDiff I(d) I(n) ω (Subtype.val : {p // f p = y} → X) := by
    intro x
    let e := achart V(d) x
    let g := achart V(n) x.val
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have hg : x.val ∈ g.val.source := mem_chart_source _ _
    have hg' : (e.val.symm (e.val x)).val ∈ g.val.source := by
      rwa [e.val.left_inv hx]
    rw [contMDiffAt_iff_of_mem_source hx hg, ModelWithCorners.range_eq_univ,
      contDiffWithinAt_univ]
    exact ⟨continuous_subtype_val.continuousAt,
      (fiber_inclusion_chart (A e) e.val (hA e) g (e.val.map_source hx) hg').1⟩
  let j (x : {p // f p = y}) := Φ t x.val
  have hj : ContMDiff I(d) I(n) ω j := hΦ.comp hι
  let Θ := scaleVolume hs.positive.volume p
  let Ωt := inducedFiberVolume Θ A hA
  have hRic (x : {p // f p = y}) :
      let e := achart V(d) x
      let q := achart V(n) (j x)
      let D := fderiv ℂ (fun v ↦ q.val (j (e.val.symm v))) (e.val x)
      ∀ u v : V(d), (ricciVolume Ωt).val e (e.val x) ![u,v] =
        hs.positive.ricci.val q (q.val (j x)) ![D u,D v] := by
    intro e q D u v
    let g := achart V(n) x.val
    let G (δ : V(d)) := g.val (e.val.symm δ).val
    let F := q.val ∘ Φ t ∘ g.val.symm
    let H (δ : V(d)) := q.val (j (e.val.symm δ))
    let z := e.val x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have hz : z ∈ e.val.target := e.val.map_source hx
    have hg : x.val ∈ g.val.source := mem_chart_source _ _
    have hg' : (e.val.symm z).val ∈ g.val.source := by
      change (e.val.symm (e.val x)).val ∈ g.val.source
      rwa [e.val.left_inv hx]
    have hq : Φ t (g.val.symm (g.val x.val)) ∈ q.val.source := by
      rw [g.val.left_inv hg]
      exact mem_chart_source _ _
    have hGval : G z = g.val x.val := by simp only [G, z, e.val.left_inv hx]
    have hFval : F (g.val x.val) = q.val (j x) := by
      simp only [F, Function.comp_apply, g.val.left_inv hg, j]
    have hF := ((hreg t g q (g.val x.val) (g.val.map_source hg) hq).1).differentiableAt (by simp)
    have hG := (fiber_inclusion_chart (A e) e.val (hA e) g hz hg').1.differentiableAt (by simp)
    have hinc : ContinuousAt (fun δ ↦ (e.val.symm δ).val) z :=
      continuous_subtype_val.continuousAt.comp (e.val.continuousAt_symm hz)
    have hcomp : F ∘ G =ᶠ[𝓝 z] H := by
      filter_upwards [hinc.eventually (g.val.open_source.eventually_mem hg')] with δ hδ
      change (e.val.symm δ).val ∈ g.val.source at hδ
      simp only [F, G, Function.comp_apply, H, j, g.val.left_inv hδ]
    have hder := hcomp.fderiv_eq (𝕜 := ℂ)
    have hF' : DifferentiableAt ℂ F (G z) := by
      rw [hGval]
      exact hF
    rw [fderiv_comp z hF' hG, hGval] at hder
    have hpull := ricciVolume_inducedFiber_apply Θ A hA e g hz hg' u v
    change (ricciVolume Ωt).val e z ![u,v] =
      (ricciVolume Θ).val g (G z) ![fderiv ℂ G z u,fderiv ℂ G z v] at hpull
    rw [hGval] at hpull
    have hcurv := hΦRic g q (g.val x.val) (g.val.map_source hg) hq
      (fderiv ℂ G z u) (fderiv ℂ G z v)
    change (ricciVolume Θ).val g (g.val x.val) ![fderiv ℂ G z u,fderiv ℂ G z v] =
      hs.positive.ricci.val q (F (g.val x.val))
        ![fderiv ℂ F (g.val x.val) (fderiv ℂ G z u),
          fderiv ℂ F (g.val x.val) (fderiv ℂ G z v)] at hcurv
    rw [hFval, ← ContinuousLinearMap.comp_apply _ _ u,
      ← ContinuousLinearMap.comp_apply _ _ v, hder] at hcurv
    exact hpull.trans hcurv
  have hv := hs.variance_le_scalar_pullback hw Ωt hj (a * d) hR hRic
  let μt := hw.measureOfVolume Ωt
  have hμt : μt = μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
    change hw.measureOfVolume (inducedFiberVolume (scaleVolume hs.positive.volume p) A hA) = _
    rw [inducedFiberVolume_scaleVolume, hw.measureOfVolume_scaleVolume]
    congr 1
    funext x
    rw [fiberPotential_apply, hp]
  have hρ : Continuous ρ := by
    have hc := (fiberPotential A hA p).contMDiff.continuous.rexp
    exact hc.congr fun x ↦ (congrArg Real.exp (fiberPotential_apply A hA p x)).trans (hp x.val)
  have hInt (k : {p // f p = y} → ℝ) :
      (∫ x, k x ∂μt) = ∫ x, k x * ρ x ∂μ := by
    rw [hμt, integral_withDensity_eq_integral_toReal_smul
      hρ.measurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) k]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hx : 0 < ρ x := Real.exp_pos _
    change (ENNReal.ofReal (ρ x)).toReal • k x = k x * ρ x
    rw [ENNReal.toReal_ofReal hx.le, smul_eq_mul, mul_comm]
  have hmass : μt.real univ = ∫ x, ρ x ∂μ := by
    simpa only [integral_const, smul_eq_mul, mul_one, one_mul] using hInt (fun _ ↦ (1 : ℝ))
  change (∫ x, (S x - (∫ y, S y ∂μt) / μt.real univ) ^ 2 ∂μt) ≤
    (1 / 2) * ∫ x, R x ∂μt at hv
  rw [hInt S, hmass, hInt R, hInt] at hv
  change 2 * (∫ x, (S x - s) ^ 2 * ρ x ∂μ) ≤ _
  linarith only [hv]

end LeanGeometry.Kahler.IsKahlerRicciShrinker
