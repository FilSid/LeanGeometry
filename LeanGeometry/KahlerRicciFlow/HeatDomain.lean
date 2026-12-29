module

public import LeanGeometry.KahlerRicciFlow.TrialHeat
public import LeanGeometry.KahlerRicciFlow.HeatLift
import Mathlib.Topology.Order.ProjIcc

/-!
# Reduction of local existence to linear existence for zero initial values

One finite cover, its enlarged open subcharts and the trial metric are
chosen before the exponent. There is no unknown function space in the
remaining linear problem. No nonzero initial data need to be solved for.
-/

public section
namespace KAWA
open Set Filter LeanGeometry Matrix
open scoped Topology Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 2600000

universe u
local notation "J" => Icc (0 : ℝ) 1
variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

local notation "slice(" f "," t ")" => (fun y ↦ f (y,t))

private theorem zero_trace {w₀ : ↥(closedForms n X)} (h₀ : IsKahler w₀) :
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
            (f : E → X × ℝ → ℝ),
            (∀ u, ContinuousOn (f u) (univ ×ˢ J)) →
            (∀ u, (∀ x, ∀ t ∈ J, f u (x,t) = 0) → u = 0) →
            (∀ u, ∀ t ∈ J, ∀ i : Chart n X, ∀ z ∈ i.val.target,
              ContDiffAt ℝ 2 (slice((f u),t) ∘ i.val.symm) z) →
            (∀ u x, f u (x,0) = 0) →
            ∀ d : E → ↥(chartForcing s e K α),
            (∀ u x, ∀ t : ↥J, 0 < t.val → HasDerivWithinAt (fun r ↦ f u (x,r))
              ((d u).val.1 (x,t)) (Iio t.val) t.val) →
            (∃ T : E →L[ℝ] ↥(chartForcing s e K α), ∀ u, T u = d u) →
            HasLeviLift (E := E) s K α (fun p u ↦
              chartLevi (fun x ↦ f u (x,p.2.val.1)) (e p.1) p.2.val.2) →
            let A := fun p : ChartPoints s K ↦ metricMatrix (g p.2.val.1) (e p.1) p.2.val.2
            (∀ r : ↥(chartForcing s e K α), ∃ u : E, ∀ p : ChartPoints s K,
              (d u).val.1 (chartPoint e p) - ((A p)⁻¹ *
                chartLevi (fun x ↦ f u (x,p.2.val.1)) (e p.1) p.2.val.2).trace.re =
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
  obtain ⟨c,hc',s,e,K,hK,hc,S,hS,ψ,hψ,hinit,hg,hH,h0,htrial⟩ :=
    exists_trial_heat_step.{u,0,u} h₀
  refine ⟨c,hc',s,e,K,hK,hc,S,hS,ψ,hψ,hinit,hg,hH,h0,?_⟩
  intro α hα hl E _ _ _ f hf hz hs hi d ht hT hB A hon
  obtain ⟨T,hT⟩ := hT
  obtain ⟨B,hB,hb⟩ := hB
  refine htrial α hα hl E (Fin 0 → ℝ) f hf hz hs T ?_ 0 ?_ B hB hb ?_
  · intro u x
    rw [hT]
    exact ht u x
  · exact fun u ↦ ⟨fun _ ↦ hi u,fun _ ↦ rfl⟩
  · intro r z
    obtain ⟨u,hu⟩ := hon r
    refine ⟨u,Subsingleton.elim _ _,fun p ↦ ?_⟩
    rw [hB,hT]
    exact hu p

/-- The only residual hypothesis after fixing the data and the exponent
is linear heat existence on the concrete zero-initial domain. The result
is a positive scalar solution before smooth bootstrapping. -/
theorem exists_scalar_of_linear_heat {w₀ : ↥(closedForms n X)} (h₀ : IsKahler w₀) :
    ∃ (c : ℝ) (hc : 0 < c) (s : Finset X) (e : X → Chart n X) (K U : X → Set (Fin n → ℂ)),
      (∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
        IsCompact (closure (U i))) ∧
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
          let A := fun p : ChartPoints s K ↦ metricMatrix (g p.2.val.1) (e p.1) p.2.val.2
          (∀ r : ↥(chartForcing s e K α), ∃ u : ↥(potentialDomain s e K U α),
            ∀ p : ChartPoints s K, u.val.2.1.val.1 (chartPoint e p) -
              ((A p)⁻¹ * chartLevi (fun x ↦ potentialValue u (x,p.2.val.1))
                (e p.1) p.2.val.2).trace.re = r.val.1 (chartPoint e p)) →
          ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ u : ↥(potentialDomain s e K U α),
            (∀ x, ψ 0 x + potentialValue u (x,0) = 0) ∧
            ∀ p : ChartPoints s K,
              let x := (chartPoint e p).1
              let t := p.2.val.1
              let Y := chartLevi (fun y ↦ potentialValue u (y,t)) (e p.1) p.2.val.2
              (A p + Y).PosDef ∧ (t ≤ ε →
                HasDerivWithinAt (fun r ↦ ψ r x + potentialValue u (x,r))
                  (kahlerLog (g t) Ω x + Real.log ((A p + Y).det.re / (A p).det.re))
                  (Icc 0 ε) t) := by
  obtain ⟨c,hc',s,e,K,hK,hc,S,hS,ψ,hψ,hinit,hg,hH,h0,htrial⟩ :=
    zero_trace h₀
  choose U hU using fun i ↦ exists_open_between_and_isCompact_closure
    (hK i).1 (e i).val.open_target (hK i).2
  refine ⟨c,hc',s,e,K,U,hU,hK,hc,S,hS,ψ,hψ,hinit,hg,hH,h0,?_⟩
  intro α hα hl A hon
  have ho := fun i ↦ (hU i).1
  have hk := fun i ↦ (hU i).2.1
  have hcomplete := potentialDomain_complete hc hα ho hk
  let D := ↥(potentialDomain s e K U α)
  have hf (v : D) : ContinuousOn (potentialValue v) (univ ×ˢ J) :=
    (v.val.1.continuous.comp
      (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))).continuousOn
  exact htrial α hα hl D potentialValue hf (fun v h ↦ potentialValue_eq_zero v h)
    (potentialValue_contDiffAt hc ho hk) (fun v x ↦ (v.property.1 x).1)
    (fun v ↦ v.val.2.1) (fun v x t ht ↦ potentialTime_spec v x t ht)
    ⟨potentialTime (s := s) (e := e) (K := K) (U := U) (α := α),fun _ ↦ rfl⟩
    (exists_potentialLevi (s := s) (e := e) (α := α) ho hk) hon

end KAWA
