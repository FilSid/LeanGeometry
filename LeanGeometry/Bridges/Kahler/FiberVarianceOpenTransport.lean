module

public import LeanGeometry.Bridges.Kahler.FiberVarianceScalar
public import LeanGeometry.Bridges.Kahler.FiberVarianceOpenMetric
public import LeanGeometry.Bridges.Kahler.FiberVarianceTransportVolume
import LeanGeometry.Bridges.Kahler.FiberVarianceTransportMeasure
import Mathlib.Tactic.Linarith

/-! # The time-slice variance on a fiber in an open set

The two inclusions send the fiber to the original ambient manifold.
The scalar transport and Ricci pairing are taken along that ambient
flow, while the density at the initial time comes from the open set.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Complex Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))

variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V(n) X] [ChartedSpace V(m) Y] [IsManifold I(n) ω X]
    [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

private local instance {U : Opens X} {q : U → Y} {y : Y} :
    MeasurableSpace {p : U // q p = y} := borel _

private local instance {U : Opens X} {q : U → Y} {y : Y} :
    BorelSpace {p : U // q p = y} := ⟨rfl⟩

/-- The weighted variance estimate for the ambient scalar transport
on a compact adapted fiber of an open submersion. -/
theorem variance_le_scalarTransport_open_fiber (hs : IsKahlerRicciShrinker w φ a)
    (U : Opens X) [hU : Nonempty U] {q : U → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}
    [ChartedSpace V(d) {p // q p = y}] [IsManifold I(d) ω {p // q p = y}]
    [CompactSpace {p // q p = y}] [PreconnectedSpace {p // q p = y}]
    (A : Chart d {p // q p = y} → OpenPartialHomeomorph U V(n))
    (hA : ∀ e, IsFiberSlice q y P (A e) e.val)
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn φ (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (hR : ∀ (g : Chart n X) z, z ∈ g.val.target →
      ∀ v, 0 ≤ hs.positive.ricci.val g z ![v, I • v]) (t : ℝ) :
    let hw := hs.openFiberMetric_positive U A hA
    let Ω := inducedFiberVolume (positive_restrictClosed hs.positive U).volume A hA
    let μ := hw.measureOfVolume Ω
    let ρ (x : {p // q p = y}) := hs.positive.scalarTransport Φ (a * d) t x.val.val
    let S (x : {p // q p = y}) := hs.positive.scalar (Φ t x.val.val) - a * d
    let R (x : {p // q p = y}) :=
      let z := Φ t x.val.val
      let g := achart V(n) z
      let Q := hs.positive.chartGradient φ g (g.val z)
      hs.positive.ricci.val g (g.val z) ![Q, I • Q]
    let s := (∫ x, S x * ρ x ∂μ) / (∫ x, ρ x ∂μ)
    2 * (∫ x, (S x - s) ^ 2 * ρ x ∂μ) ≤ ∫ x, R x * ρ x ∂μ := by
  intro hw Ω μ ρ S R s
  obtain ⟨hΦ, p, hp, hΦRic⟩ := hs.positive.exists_scalarTransport_volume hs.equation Φ hγ hreg d t
  have hι : ContMDiff I(d) I(n) ω (Subtype.val : {p // q p = y} → U) := by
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
  let j (x : {p // q p = y}) := Φ t x.val.val
  have hj : ContMDiff I(d) I(n) ω j := (hΦ.comp contMDiff_subtype_val).comp hι
  let Θ := scaleVolume (positive_restrictClosed hs.positive U).volume (primitiveOn U p)
  let Ωt := inducedFiberVolume Θ A hA
  have hRic (x : {p // q p = y}) :
      let e := achart V(d) x
      let k := achart V(n) (j x)
      let D := fderiv ℂ (fun v ↦ k.val (j (e.val.symm v))) (e.val x)
      ∀ u v : V(d), (ricciVolume Ωt).val e (e.val x) ![u,v] =
        hs.positive.ricci.val k (k.val (j x)) ![D u,D v] := by
    intro e k D u v
    let b := achart V(n) x.val
    let g := achart V(n) x.val.val
    have hb : b.val = g.val.subtypeRestr hU := rfl
    let G (δ : V(d)) := b.val (e.val.symm δ).val
    let F := k.val ∘ Φ t ∘ g.val.symm
    let H (δ : V(d)) := k.val (j (e.val.symm δ))
    let z := e.val x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have hz : z ∈ e.val.target := e.val.map_source hx
    have hg : x.val.val ∈ g.val.source := mem_chart_source _ _
    have hb' : (e.val.symm z).val ∈ b.val.source := by
      change (e.val.symm (e.val x)).val ∈ b.val.source
      rw [e.val.left_inv hx]
      exact mem_chart_source _ _
    have hGval : G z = g.val x.val.val := by
      change b.val (e.val.symm (e.val x)).val = _
      rw [e.val.left_inv hx, hb]
      rfl
    have hFval : F (g.val x.val.val) = k.val (j x) := by
      simp only [F, Function.comp_apply, g.val.left_inv hg, j]
    have hk : Φ t (g.val.symm (g.val x.val.val)) ∈ k.val.source := by
      rw [g.val.left_inv hg]
      exact mem_chart_source _ _
    have hF := ((hreg t g k (g.val x.val.val) (g.val.map_source hg) hk).1).differentiableAt (by simp)
    have hG := (fiber_inclusion_chart (A e) e.val (hA e) b hz hb').1.differentiableAt (by simp)
    have hinc : ContinuousAt (fun δ ↦ (e.val.symm δ).val) z :=
      continuous_subtype_val.continuousAt.comp (e.val.continuousAt_symm hz)
    have hcomp : F ∘ G =ᶠ[𝓝 z] H := by
      filter_upwards [hinc.eventually (b.val.open_source.eventually_mem hb')] with δ hδ
      have hδ' : G δ ∈ (g.val.subtypeRestr hU).target := by
        rw [← hb]
        exact b.val.map_source hδ
      have hinv := g.val.subtypeRestr_symm_apply hU hδ'
      rw [← hb] at hinv
      change (b.val.symm (b.val (e.val.symm δ).val)).val = g.val.symm (G δ) at hinv
      rw [b.val.left_inv hδ] at hinv
      change k.val (Φ t (g.val.symm (G δ))) = k.val (Φ t (e.val.symm δ).val.val)
      rw [← hinv]
    have hder := hcomp.fderiv_eq (𝕜 := ℂ)
    have hF' : DifferentiableAt ℂ F (G z) := by
      rw [hGval]
      exact hF
    rw [fderiv_comp z hF' hG, hGval] at hder
    have hpull := ricciVolume_inducedFiber_apply Θ A hA e b hz hb' u v
    change (ricciVolume Ωt).val e z ![u,v] =
      (ricciVolume Θ).val b (G z) ![fderiv ℂ G z u,fderiv ℂ G z v] at hpull
    have hbRic := hs.positive.ricciVolume_scale_restrictClosed_chart U p b g hb (b.val.map_source hb')
    change (ricciVolume Θ).val b (G z) = (ricciVolume (scaleVolume hs.positive.volume p)).val g (G z)
      at hbRic
    rw [hbRic, hGval] at hpull
    have hcurv := hΦRic g k (g.val x.val.val) (g.val.map_source hg) hk
      (fderiv ℂ G z u) (fderiv ℂ G z v)
    change (ricciVolume (scaleVolume hs.positive.volume p)).val g (g.val x.val.val)
      ![fderiv ℂ G z u,fderiv ℂ G z v] =
      hs.positive.ricci.val k (F (g.val x.val.val))
        ![fderiv ℂ F (g.val x.val.val) (fderiv ℂ G z u),
          fderiv ℂ F (g.val x.val.val) (fderiv ℂ G z v)] at hcurv
    rw [hFval, ← ContinuousLinearMap.comp_apply _ _ u,
      ← ContinuousLinearMap.comp_apply _ _ v, hder] at hcurv
    exact hpull.trans hcurv
  have hv := hs.variance_le_scalar_pullback hw Ωt hj (a * d) hR hRic
  let μt := hw.measureOfVolume Ωt
  have hμt : μt = μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
    change hw.measureOfVolume
      (inducedFiberVolume (scaleVolume (positive_restrictClosed hs.positive U).volume (primitiveOn U p)) A hA) = _
    rw [inducedFiberVolume_scaleVolume, hw.measureOfVolume_scaleVolume]
    congr 1
    funext x
    rw [fiberPotential_apply]
    exact congrArg ENNReal.ofReal (hp x.val.val)
  have hρ : Continuous ρ := by
    have hc := (fiberPotential A hA (primitiveOn U p)).contMDiff.continuous.rexp
    exact hc.congr fun x ↦ hp x.val.val
  have hInt (k : {p // q p = y} → ℝ) :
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
