module

import LeanGeometry.KahlerRicciFlow.HeatPerturbation
import Mathlib.Util.AssertNoSorry

namespace KAWA

open Set Filter Matrix LeanGeometry
open scoped Topology Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise

local notation "J" => Icc (0 : ℝ) 1
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
variable {s : Finset X} {K : X → Set (Fin n → ℂ)} {α : ℝ} {e : X → Chart n X}
  {S : ℝ} {w : ℝ → ↥(closedForms n X)}
local notation "P" => ChartPoints s K
local notation "G" => (chartForcing s e K α)
local notation "π" => (chartPoint (s := s) (K := K) e)
local notation "slice(" f "," t ")" => (fun y ↦ f (y,t))


example (u : X → ℝ) (i : Chart n X) (z : V) :
    chartLevi u i z = leviMatrix (fderiv ℝ (fderiv ℝ (u ∘ i.val.symm)) z) := rfl

example {u : X → ℝ} (e f : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hx : e.val.symm z ∈ f.val.source)
    (hu : ContDiffAt ℝ 2 (u ∘ f.val.symm) (f.val (e.val.symm z))) :
    let D := LinearMap.toMatrix' (fderiv ℂ (f.val ∘ e.val.symm) z).toLinearMap
    chartLevi u e z = Dᴴ * chartLevi u f (f.val (e.val.symm z)) * D :=
  chartLevi_change e f hz hx hu

example {w : ↥(closedForms n X)} (hw : IsKahler w)
    {u : X → ℝ} (e f : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hx : e.val.symm z ∈ f.val.source)
    (hu : ContDiffAt ℝ 2 (u ∘ f.val.symm) (f.val (e.val.symm z))) :
    ((metricMatrix w e z)⁻¹ * chartLevi u e z).trace =
      ((metricMatrix w f (f.val (e.val.symm z)))⁻¹ *
        chartLevi u f (f.val (e.val.symm z))).trace :=
  trace_chartLevi_change hw e f hz hx hu

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

example (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) (hl : α < 1)
    {H : X × ℝ → ℝ} (hH : SmoothScalarFamily (n := n) H S) (h0 : ∀ x, H (x,0) = 0)
    (f : E → X × ℝ → ℝ) (hf : ∀ u, ContinuousOn (f u) (univ ×ˢ J))
    (hz : ∀ u, (∀ x, ∀ t ∈ J, f u (x,t) = 0) → u = 0)
    (hs : ∀ u, ∀ t ∈ J, ∀ i : Chart n X, ∀ z ∈ i.val.target,
      ContDiffAt ℝ 2 (slice((f u),t) ∘ i.val.symm) z)
    (T : E →L[ℝ] G)
    (ht : ∀ u x, ∀ t : ↥J, 0 < t.val → HasDerivWithinAt (fun r ↦ f u (x,r))
      ((T u).val.1 (x,t)) (Iio t.val) t.val)
    (I : E →L[ℝ] Z) (hi : ∀ u, I u = 0 ↔ ∀ x, f u (x,0) = 0)
    (B : P → E →L[ℝ] M)
    (hB : ∀ p u, B p u = chartLevi slice((f u),p.2.val.1) (e p.1) p.2.val.2)
    (hb : ∀ i j, ∃ L R : E →L[ℝ] ↥(chartPieces s K α), ∀ u p,
      (L u).val.1 p = (B p u i j).re ∧ (R u).val.1 p = (B p u i j).im)
    (hon : ∀ g : G, ∀ z : Z, ∃ u, I u = z ∧ ∀ p : P, (T u).val.1 (π p) -
      ((metricMatrix (w p.2.val.1) (e p.1) p.2.val.2)⁻¹ * B p u).trace.re = g.val.1 (π p)) :
    let A := fun p : P ↦ metricMatrix (w p.2.val.1) (e p.1) p.2.val.2
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ u : E, (∀ x, f u (x,0) = 0) ∧
      ∀ p : P, (A p + B p u).PosDef ∧
        (H ((π p).1,p.2.val.1) + ((T u).val.1 (π p) -
          Real.log ((A p + B p u).det.re / (A p).det.re)) =
            rightTimeShift ε (fun r ↦ H ((π p).1,r)) p.2.val.1) ∧
        (p.2.val.1 ≤ ε →
        H ((π p).1,p.2.val.1) + (T u).val.1 (π p) =
          Real.log ((A p + B p u).det.re / (A p).det.re)) :=
  hw.perturb_heat hS hp hK hc hα hl hH h0 f hf hz hs T ht I hi B hB hb hon

-- The metric and the smooth residual here come from an arbitrary initial
-- Kähler metric. One variation gives both initial data and the common
-- nonlinear equation on all charts. Only the linear problem is supplied.
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

example {w₀ : ↥(closedForms n X)} (h₀ : IsKahler w₀) :
    ∃ (c : ℝ) (hc : 0 < c) (s : Finset X) (e : X → Chart n X) (K : X → Set (Fin n → ℂ)),
      (∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target) ∧
      (∀ y, ∃ i ∈ s, y ∈ (e i).val.source ∧ (e i).val y ∈ interior (K i)) ∧
      ∃ S : ℝ, 1 < S ∧ ∃ ψ : ℝ → FunR,
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1) S ∧ ψ 0 = 0 ∧
        let g := fun t : ℝ ↦ c • w₀ + t • (-ricciForm w₀ h₀) + ddC n X (ψ t)
        let Ω := kahlerVolume (c • w₀) (h₀.smul hc)
        let H : X × ℝ → ℝ := fun p ↦ derivWithin (fun r ↦ ψ r p.1) (Ico 0 S) p.2 -
          kahlerLog (g p.2) Ω p.1
        (∀ t ∈ Ico 0 S, IsKahler (g t)) ∧ SmoothScalarFamily (n := n) H S ∧
        (∀ x, H (x,0) = 0) ∧
        ∀ α : ℝ, 0 < α → α < 1 →
          ∀ (f : E → X × ℝ → ℝ),
            (∀ u, ContinuousOn (f u) (univ ×ˢ J)) →
            (∀ u, (∀ x, ∀ t ∈ J, f u (x,t) = 0) → u = 0) →
            (∀ u, ∀ t ∈ J, ∀ i : Chart n X, ∀ z ∈ i.val.target,
              ContDiffAt ℝ 2 (slice((f u),t) ∘ i.val.symm) z) →
            ∀ T : E →L[ℝ] ↥(chartForcing s e K α),
            (∀ u x, ∀ t : ↥J, 0 < t.val → HasDerivWithinAt (fun r ↦ f u (x,r))
              ((T u).val.1 (x,t)) (Iio t.val) t.val) →
            ∀ I : E →L[ℝ] Z, (∀ u, I u = 0 ↔ ∀ x, f u (x,0) = 0) →
            ∀ B : ChartPoints s K → E →L[ℝ] M,
            (∀ p u, B p u = chartLevi slice((f u),p.2.val.1) (e p.1) p.2.val.2) →
            (∀ i j, ∃ L R : E →L[ℝ] ↥(chartPieces s K α), ∀ u p,
              (L u).val.1 p = (B p u i j).re ∧ (R u).val.1 p = (B p u i j).im) →
            let A := fun p : ChartPoints s K ↦ metricMatrix (g p.2.val.1) (e p.1) p.2.val.2
            (∀ r : ↥(chartForcing s e K α), ∀ z : Z, ∃ u, I u = z ∧ ∀ p : ChartPoints s K,
              (T u).val.1 (chartPoint e p) - ((A p)⁻¹ * B p u).trace.re =
                r.val.1 (chartPoint e p)) →
            ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ u : E, (∀ x, f u (x,0) = 0) ∧
              ∀ p : ChartPoints s K, (A p + B p u).PosDef ∧ (p.2.val.1 ≤ ε →
                H ((chartPoint e p).1,p.2.val.1) + (T u).val.1 (chartPoint e p) =
                  Real.log ((A p + B p u).det.re / (A p).det.re)) := by
  obtain ⟨c,hc',s',e',K',hK,hc,S',hS,ψ,hψ,hinit,hg,hH,h0,_⟩ := exists_trial_chartForcing h₀
  refine ⟨c,hc',s',e',K',hK,hc,S',hS,ψ,hψ,hinit,hg,hH,h0,?_⟩
  intro β hβ hl f hf hz hs T ht I hi B hB hb A hon
  have hw := smoothMetricFamily_of_potential (c • w₀) (-ricciForm w₀ h₀) hψ
  have hr := hw.perturb_heat hS (fun t h ↦ hg t ⟨h.1,h.2.trans_lt hS⟩)
    hK hc hβ hl hH h0 f hf hz hs T ht I hi B hB hb hon
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 :=
    Filter.Eventually.and self_mem_nhdsWithin
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one))
  obtain ⟨ε,⟨u,hu,he⟩,hε,hε'⟩ := (hr.and hsmall).exists
  exact ⟨ε,hε,hε',u,hu,fun p ↦ ⟨(he p).1,(he p).2.2⟩⟩

end KAWA

assert_no_sorry KAWA.chartLevi
assert_no_sorry KAWA.chartLevi_change
assert_no_sorry KAWA.trace_chartLevi_change
assert_no_sorry KAWA.SmoothMetricFamily.perturb_heat
