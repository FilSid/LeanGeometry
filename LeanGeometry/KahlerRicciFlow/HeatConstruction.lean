module

public import LeanGeometry.KahlerRicciFlow.HeatBounds
public import LeanGeometry.KahlerRicciFlow.HeatExtension
public import LeanGeometry.KahlerRicciFlow.HeatRecovery

/-!
# The nonlinear trial and recovery of the flow from spatial regularity

The linear input has no time dependence. It uses one exponent,
requires no given Schauder constants and allows arbitrary data at zero.
The separate regularity obligation concerns only spatial jets of the
actual nonlinear solution on the interiors of the covering charts.
-/

public section
namespace KAWA
open Matrix Set Filter
open scoped Manifold Topology ContDiff ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 2400000

/-- Reduction of the short-time construction to the autonomous heat
problem on the trial slices and spatial regularity on the cover. -/
theorem exists_trial_of_autonomous_heat (g₀ : KahlerMetric n X) :
    ∃ (c : ℝ) (hc : 0 < c) (s : Finset X) (e : X → Chart n X) (K U : X → Set (Fin n → ℂ)),
      (∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
        IsCompact (closure (U i))) ∧
      (∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target) ∧
      (∀ y, ∃ i ∈ s, y ∈ (e i).val.source ∧ (e i).val y ∈ interior (K i)) ∧
      ∃ S : ℝ, 1 < S ∧ ∃ ψ : ℝ → FunR,
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1) S ∧ ψ 0 = 0 ∧
        let g := fun t : ℝ ↦ c • g₀.val + t • (-ricciForm g₀.val g₀.property) + ddC n X (ψ t)
        let Ω := kahlerVolume (c • g₀.val) (g₀.property.smul hc)
        let H : X × ℝ → ℝ := fun p ↦ derivWithin (fun r ↦ ψ r p.1) (Ico 0 S) p.2 -
          kahlerLog (g p.2) Ω p.1
        (∀ t ∈ Ico 0 S, IsKahler (g t)) ∧ SmoothScalarFamily (n := n) H S ∧
        (∀ x, H (x,0) = 0) ∧
        ∀ α : ℝ, 0 < α → α < 1 →
          let A := fun p : ChartPoints s K ↦ metricMatrix (g p.2.val.1) (e p.1) p.2.val.2
          (∀ a : ↥(Icc (0 : ℝ) 1), ∀ f : ↥(chartForcing s e K α),
            ∃ u : ↥(potentialDomain s e K U α), ∀ p : ChartPoints s K,
              chartHeat (fun q ↦ metricMatrix (g a.val) (e q.1) q.2.val.2) u p =
                f.val.1 (chartPoint e p)) →
          ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ u : ↥(potentialDomain s e K U α),
            (∀ x, ψ 0 x + potentialValue u (x,0) = 0) ∧
            (∀ p : ChartPoints s K,
              let x := (chartPoint e p).1
              let t := p.2.val.1
              let Y := chartLevi (fun y ↦ potentialValue u (y,t)) (e p.1) p.2.val.2
              (A p + Y).PosDef ∧ (t ≤ ε →
                HasDerivWithinAt (fun r ↦ ψ r x + potentialValue u (x,r))
                  (kahlerLog (g t) Ω x + Real.log ((A p + Y).det.re / (A p).det.re))
                  (Icc 0 ε) t)) ∧
            ∀ T : ℝ, ∀ hT : 0 < T, T ≤ ε →
              (∀ i ∈ s,
              let v := fun p : V × ℝ ↦ potentialValue u ((e i).val.symm p.1, p.2)
              (∀ p ∈ interior (K i) ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (fun y ↦ v (y, p.2)) p.1) ∧
              ∀ k, ContinuousOn (fun p : V × ℝ ↦ iteratedFDeriv ℝ k (fun y ↦ v (y, p.2)) p.1)
                (interior (K i) ×ˢ Icc 0 T)) →
              ∃! w, SolvesKRF (mul_pos (inv_pos.mpr hc) hT) g₀ w :=
  (exists_scalar_of_linear_heat g₀.property).elim fun c h ↦
    h.elim fun hc h ↦ h.elim fun s h ↦ h.elim fun e h ↦ h.elim fun K h ↦ h.elim fun U h ↦
    h.elim fun hU h ↦ h.elim fun hK h ↦ h.elim fun hcov h ↦ h.elim fun S h ↦
    h.elim fun hS h ↦ h.elim fun ψ h ↦ h.elim fun hψ h ↦ h.elim fun hinit h ↦
    h.elim fun hg h ↦ h.elim fun hH h ↦ h.elim fun h0 htrial ↦
      ⟨c,hc,s,e,K,U,hU,hK,hcov,S,hS,ψ,hψ,hinit,hg,hH,h0,fun α hα hl hs ↦
        let hw := smoothMetricFamily_of_potential (c • g₀.val) (-ricciForm g₀.val g₀.property) hψ
        (hw.exists_heat_bounds hS (fun t ht ↦ hg t ⟨ht.1,ht.2.trans_lt hS⟩) hK hcov
          (fun i ↦ (hU i).1) (fun i ↦ (hU i).2.1) hα hl hs).elim fun _ hb ↦
        (htrial α hα hl (fun r ↦ (hb.2.2.2.1 r).exists)).elim fun ε h ↦ h.elim fun hε h ↦ h.elim fun he h ↦
        h.elim fun u h ↦ h.elim fun hz hd ↦
          ⟨ε,hε,he,u,hz,hd,fun _ hT hle hsp ↦
            let hf := smoothScalarFamily_of_trial_spatial_jets hT hle he.le hS hK hcov
              (c • g₀.val) (-ricciForm g₀.val g₀.property)
              (kahlerVolume (c • g₀.val) (g₀.property.smul hc))
              hψ (potentialValue u) hg hH hd hsp
            solvesKRF_of_trial_variation g₀ hc hT hle he.le hK hcov ψ (potentialValue u)
              hf hz (fun t ht ↦ hg t ⟨ht.1, ht.2.trans (hle.trans_lt (he.trans hS))⟩) hd⟩⟩

end KAWA
