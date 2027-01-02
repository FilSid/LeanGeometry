module

public import LeanGeometry.Ilmanen1995.LabeledComponentDisks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The selected atlas and the full approximating cut components

This version is pointwise in the center. Whole components are embedded
on the regular cuts themselves. The same limiting marked measures work
for every tolerance meeting the small-energy and drift hypotheses.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "coeff" => ((3 + 8192 * 4) * 67108864 : ℝ)

variable {M E X : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M]
    [BorelSpace M] [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace X]
    {F : ℝ × M → E} {μ : ℝ → Measure M}
    {y : E} {T D : ℝ} {G : ℕ} {k t : ℕ → ℝ} {ν : ℝ → Measure E}
    {θ : E → ℝ} {Q : Set E} {f : X → E} {A : EmbeddedShrinkerChartAtlas E} {Y : Opens X}

/-- At each regular center, choose all components, their cut radii and
their marked limits before testing any admissible energy tolerance. -/
public theorem HasGraphDiskSelection.eventually_component_disks
    (h : HasGraphDiskSelection F μ y T D G k t ν Q θ f A)
    (hf : range f = (ν (-1)).support)
    (hθ : ∀ z ∈ (ν (-1)).support \ Q, (Nat.card (f ⁻¹' {z}) : ℝ) = θ z)
    (b : A.manifold ≃ Y) (hw : (Y : Set X) = f ⁻¹' Qᶜ)
    (hb : ∀ z, f (b z).val = A.immersion z) :
    ∃ (S : ℕ → ProperImmersedSurfaceSlice M E) (Λ : Measure E)
        (W : Measure (SurfaceVarifoldPoint E)),
      (∀ n, (S n).position = fun x ↦ (k n)⁻¹ • (F (T + k n ^ 2 * t n,x) - y)) ∧
      Λ.Regular ∧ VagueMeasureTendsto (fun n ↦ (S n).curvatureEnergyMeasure) atTop Λ ∧
      VagueMeasureTendsto (fun n ↦ (S n).varifold) atTop W ∧
      Q = {p | ENNReal.ofReal (branchedConcentrationThreshold D ^ 2) ≤ Λ {p}} ∧
      HasSelectedAtlas S W ν θ Q A ∧
      ∀ p ∈ (ν (-1)).support \ Q, ∃ m : ℕ, 0 < m ∧ θ p = m ∧
        ∀ η ∈ Ioc (0:ℝ) (1/10^14), ∀ᶠ r : ℝ in 𝓝[>] 0,
          ball p r ⊆ Qᶜ ∧ ∃ s ∈ Icc (r/4) (r/2),
            ∃ V : Fin m → Measure (SurfaceVarifoldPoint E),
              HasEmbeddedComponentSequence S p (r/4) s η V ∧
              HasLocalUnitComponents W θ p s V ∧
              ∀ ε ∈ Ioc (0:ℝ) (1/10^14), ∀ R > 0, r ≤ ε/R → ball p r ⊆ ball 0 R →
                Λ (ball p r) < ENNReal.ofReal (ε^2) →
                HasUniformSheetEstimates S W θ p r (r/4) (coeff*ε) V ∧
                HasAtlasGraphDisks W (ν (-1)) Q θ f A p r (s/819200) (coeff*ε) V := by
  obtain ⟨W, Z, τ, P, d, Λ, S, hd, hi, hreg, hsel, hQ, hA, _⟩ := h
  obtain ⟨_, _, _, hpos, hv, _, hΛ, _⟩ := hsel.1
  let _ : Λ.Regular := hreg
  obtain ⟨Q',hQ',hc⟩ := hi.unit_component_limits_at_threshold hsel hd.2
    (branchedConcentrationThreshold_pos D) le_rfl
  have hQQ : Q' = Q := hQ'.1.trans hQ.1.symm
  subst Q'
  refine ⟨S,Λ,W,fun n ↦ (hpos n).2.2.1,hreg,hΛ,hv,hQ.1,hA,?_⟩
  intro p hp
  obtain ⟨m,hm,hmp,hcut⟩ := hc p hp
  obtain ⟨L, hL, _⟩ := (P 0 p).property
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (lt_of_lt_of_le (show 0 < Module.finrank ℝ L by rw [hL]; norm_num) (Submodule.finrank_le L))
  refine ⟨m,hm,hmp,?_⟩
  intro η hη
  obtain ⟨u,hu,hp'⟩ := Metric.mem_nhds_iff.mp (hQ.2.2.2.1.isOpen_compl.mem_nhds hp.2)
  have ht : Tendsto (fun r : ℝ ↦ r / 4) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).div_const 4)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact div_pos hr (by norm_num)
  filter_upwards [ht.eventually (hcut η hη.1), Ioo_mem_nhdsGT hu] with r hcut hr
  obtain ⟨s,hs,V,he,hc',_⟩ := hcut
  have hs' : s ∈ Icc (r/4) (r/2) := ⟨hs.1,by linarith [hs.2]⟩
  have hreg' := (ball_subset_ball hr.2.le).trans hp'
  refine ⟨hreg',s,hs',V,he,hc',?_⟩
  intro ε hε R hR hrR hball hmass
  have hg := hi.2.2.2.2.1
  have hest := he.uniform_estimates hc' hsel hg hs.1 hη hε hR ⟨hr.1,hrR⟩ hball hmass
  have hst : 0 < s/819200 := by linarith [hr.1,hs.1]
  have hdisk := hest.disks (by linarith [hr.1]) (by linarith [hε.2])
    (show s/819200 ∈ Ioc (0:ℝ) ((r/4)/409600) from ⟨hst,by linarith [hs'.2]⟩)
  exact ⟨hest,hest.atlas_disks hdisk hg hi.2.2.2.1 hf hθ b hw hb hr.1 hst
    (by linarith [hr.1,hs'.2]) ((ball_subset_ball (by linarith [hr.1,hs'.2])).trans hreg')⟩

end LeanGeometry.Ilmanen1995
