module

public import LeanGeometry.KahlerRicciFlow.HeatRegularity
public import LeanGeometry.KahlerRicciFlow.MetricLinearization
import LeanGeometry.Analysis.PDE.InitialTimeExtension

/-!
# Initial time extension for the trial equation in KAWA §3.3

On each open piece the logarithmic equation yields smoothness on the closed
time slab once all spatial jets are continuous. We extend through time zero
in that chart and transport the germ to every other chart.
-/

public section
namespace KAWA
open Matrix Set Filter LeanGeometry
open scoped Manifold Topology ContDiff ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
variable {s : Finset X} {e : X → Chart n X} {K : X → Set (Fin n → ℂ)} {T : ℝ}

set_option maxHeartbeats 1200000 in
/-- A finite chart cover with joint one-sided smoothness supplies ambient
smooth germs in every chart on the half-open cylinder. -/
theorem smoothScalarFamily_of_contDiffOn_cover (hT : 0 < T)
    (hcov : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    {F : X × ℝ → ℝ}
    (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (fun p : V × ℝ ↦ F ((e i).val.symm p.1, p.2))
      (interior (K i) ×ˢ Icc 0 T)) : SmoothScalarFamily (n := n) F T := by
  intro c t z ht hz
  obtain ⟨i, hi, hx, hy⟩ := hcov (c.val.symm z)
  obtain ⟨W, hw, hyw, _, g, hg, he⟩ := exists_extension_near_initial_face
    isOpen_interior hT (hf i hi) isCompact_singleton (singleton_subset_iff.mpr hy)
  let a (p : ℝ × V) := (e i).val (c.val.symm p.2)
  have ha : ContDiffAt ℝ ∞ a (t, z) :=
    (((chart_change_contDiffAt c (e i) hz hx).of_le (m := ∞) (by simp)).restrict_scalars ℝ).comp
      (f := Prod.snd) (t, z) contDiffAt_snd
  have hw' : a (t, z) ∈ W := hyw (mem_singleton _)
  have hn := (hw.prod isOpen_Iio).mem_nhds
    (show (a (t, z), t) ∈ W ×ˢ Iio T from ⟨hw', ht.2⟩)
  refine ⟨fun p ↦ g (a p, p.1),
    (hg.contDiffAt hn).comp (t, z) (ha.prodMk contDiffAt_fst), ?_⟩
  have hmem : ∀ᶠ p : ℝ × V in 𝓝 (t, z), c.val.symm p.2 ∈ (e i).val.source :=
    ((c.val.continuousAt_symm hz).comp (x := (t, z)) continuousAt_snd).eventually
      ((e i).val.open_source.eventually_mem hx)
  filter_upwards [self_mem_nhdsWithin, hmem.filter_mono nhdsWithin_le_nhds,
    (ha.continuousAt.eventually (hw.eventually_mem hw')).filter_mono nhdsWithin_le_nhds]
    with p hp hp' hpw
  rw [he (show (a p, p.1) ∈ W ×ˢ Icc 0 T from ⟨hpw, hp.1.1, hp.1.2.le⟩)]
  simp only [a, (e i).val.left_inv hp']

variable [T2Space X] [CompactSpace X]

set_option maxHeartbeats 1700000 in
/-- For the trial perturbation it suffices to establish continuity of the
arbitrary-order spatial jets of the variation on the chart interiors.
The time derivatives and smooth extension at zero follow from the equation. -/
theorem smoothScalarFamily_of_trial_spatial_jets {ε S : ℝ}
    (hT : 0 < T) (htε : T ≤ ε) (hε : ε ≤ 1) (hS : 1 < S)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hcov : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (w₀ χ : ↥(closedForms n X)) (Ω : PositiveVolume n X) {ψ : ℝ → FunR}
    (hψ : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1) S)
    (u : X × ℝ → ℝ) :
    let g := fun t : ℝ ↦ w₀ + t • χ + ddC n X (ψ t)
    (∀ t ∈ Ico 0 S, IsKahler (g t)) →
    SmoothScalarFamily (n := n) (fun p : X × ℝ ↦
      derivWithin (fun r ↦ ψ r p.1) (Ico 0 S) p.2 - kahlerLog (g p.2) Ω p.1) S →
    (∀ p : ChartPoints s K,
      let t := p.2.val.1
      let x := (chartPoint e p).1
      let A := metricMatrix (g t) (e p.1) p.2.val.2
      let Y := chartLevi (fun y ↦ u (y,t)) (e p.1) p.2.val.2
      (A + Y).PosDef ∧ (t ≤ ε →
        HasDerivWithinAt (fun r ↦ ψ r x + u (x,r))
          (kahlerLog (g t) Ω x + Real.log ((A + Y).det.re / A.det.re)) (Icc 0 ε) t)) →
    (∀ i ∈ s,
      let v := fun p : V × ℝ ↦ u ((e i).val.symm p.1, p.2)
      (∀ p ∈ interior (K i) ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (fun y ↦ v (y, p.2)) p.1) ∧
      ∀ k, ContinuousOn (fun p : V × ℝ ↦ iteratedFDeriv ℝ k (fun y ↦ v (y, p.2)) p.1)
        (interior (K i) ×ˢ Icc 0 T)) →
    SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1 + u p) T := by
  intro g hg hH hd hsp
  apply smoothScalarFamily_of_contDiffOn_cover hT hcov
  intro i hi
  have hsub : interior (K i) ⊆ (e i).val.target := interior_subset.trans (hK i).2
  refine contDiffOn_chart_of_trial_evolution (e i) isOpen_interior hsub hT
    ((htε.trans hε).trans_lt hS) w₀ χ Ω hψ u hg hH (hsp i hi).1 (hsp i hi).2 ?_
  intro p hp
  have he : p.2 ≤ ε := hp.2.2.trans htε
  let q : ChartPoints s K :=
    ⟨⟨i, hi⟩, ⟨(p.2, p.1), ⟨hp.2.1, he.trans hε⟩, interior_subset hp.1⟩⟩
  exact ⟨(hd q).1, ((hd q).2 he).mono (Icc_subset_Icc_right htε)⟩

end KAWA
