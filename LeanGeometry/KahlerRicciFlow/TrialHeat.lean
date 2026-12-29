module

public import LeanGeometry.KahlerRicciFlow.ForcingTime
public import LeanGeometry.KahlerRicciFlow.HeatPerturbation
import Mathlib.Tactic.Abel

/-!
# A positive solution of the short-time scalar equation from linear solvability

For any initial form the trial data are constructed first. The conditional
step only uses the order-two realization of the variations and surjectivity
of the time-dependent linear heat operator with initial data. The equation
holds for the sum of the trial and the variation, including at time zero.
No smoothness improvement is asserted.
-/

public section
namespace KAWA


open Set Filter Matrix LeanGeometry
open scoped Topology Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise

local notation "J" => Icc (0 : ℝ) 1
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

universe u v

local notation "slice(" f "," t ")" => (fun y ↦ f (y,t))
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- The same dilation, time interval, metric, trial and finite cover work
for every exponent. For a Banach realization with linear heat existence,
one potential has zero initial value and solves the actual logarithmic
equation in each chart on a common closed interval. The logarithm is
split into the trial logarithm and the logarithm of the determinant ratio.
The result stops before parabolic regularity and removal of the dilation. -/
theorem exists_trial_heat_step {w₀ : ↥(closedForms n X)} (h₀ : IsKahler w₀) :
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
          ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
            (Z : Type v) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
            (f : E → X × ℝ → ℝ),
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
            ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ u : E, (∀ x, ψ 0 x + f u (x,0) = 0) ∧
              ∀ p : ChartPoints s K,
                let x := (chartPoint e p).1
                let t := p.2.val.1
                let Y := chartLevi slice((f u),t) (e p.1) p.2.val.2
                (A p + Y).PosDef ∧ (t ≤ ε →
                  HasDerivWithinAt (fun r ↦ ψ r x + f u (x,r))
                    (kahlerLog (g t) Ω x + Real.log ((A p + Y).det.re / (A p).det.re))
                    (Icc 0 ε) t) := by
  obtain ⟨c,hc',s',e',K',hK,hc,S',hS,ψ,hψ,hinit,hg,hH,h0,_⟩ := exists_trial_chartForcing h₀
  refine ⟨c,hc',s',e',K',hK,hc,S',hS,ψ,hψ,hinit,hg,hH,h0,?_⟩
  intro β hβ hl E _ _ _ Z _ _ _ f hf hz hs T ht I hi B hB hb A hon
  have hw := smoothMetricFamily_of_potential (c • w₀) (-ricciForm w₀ h₀) hψ
  have hr := hw.perturb_heat hS (fun t h ↦ hg t ⟨h.1,h.2.trans_lt hS⟩)
    hK hc hβ hl hH h0 f hf hz hs T ht I hi B hB hb hon
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 :=
    Filter.Eventually.and self_mem_nhdsWithin
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one))
  obtain ⟨ε,⟨u,hu,he⟩,hε,hε'⟩ := (hr.and hsmall).exists
  refine ⟨ε,hε,hε',u,?_,?_⟩
  · intro x
    simp [hinit,hu]
  intro p x t Y
  have hy : B p u = Y := hB p u
  rw [← hy]
  refine ⟨(he p).1,fun h ↦ ?_⟩
  have ht' : t ∈ J := p.2.property.1
  have sub : Icc 0 ε ⊆ J := Icc_subset_Icc_right hε'.le
  have sub' : J ⊆ Ico 0 S' := fun _ hr ↦ ⟨hr.1, hr.2.trans_lt hS⟩
  have hψ' : HasDerivWithinAt (fun r ↦ ψ r x)
      (derivWithin (fun r ↦ ψ r x) (Ico 0 S') t) (Ico 0 S') t :=
    ((hψ.contDiffOn_time x).differentiableOn (by simp) t (sub' ht')).hasDerivWithinAt
  have hcont : ContinuousOn (fun r ↦ f u (x,r)) J :=
    (hf u).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hr ↦ ⟨mem_univ _, hr⟩)
  have hf' := chartForcing_hasDerivWithinAt hc hβ (T u) x hcont (ht u x) ⟨t,ht'⟩
  have hd := (hψ'.mono (sub.trans sub')).add (hf'.mono sub)
  have eq := (he p).2.2 h
  change derivWithin (fun r ↦ ψ r x) (Ico 0 S') t -
    kahlerLog (c • w₀ + t • (-ricciForm w₀ h₀) + ddC n X (ψ t))
      (kahlerVolume (c • w₀) (h₀.smul hc')) x +
    (T u).val.1 (x,⟨t,ht'⟩) = Real.log ((A p + B p u).det.re / (A p).det.re) at eq
  rw [← eq]
  convert hd using 1
  abel

end KAWA
