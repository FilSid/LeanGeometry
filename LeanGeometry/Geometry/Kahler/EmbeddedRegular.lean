module

public import LeanGeometry.Geometry.Kahler.AnalyticDescent
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! # Analytic regularity on the embedded base

Use local parametrizations of the embedded space admitting holomorphic
ambient coordinate extensions. Holomorphic germs compose in these charts.
Transport by a holomorphic flow preserves the analytic regular locus.
-/

public section
namespace LeanGeometry.Kahler

open Filter Set Topology
open scoped ContDiff

variable {d k m : ℕ} {Y : Type*} [TopologicalSpace Y]
local notation "V(" n ")" => (Fin n → ℂ)
variable {p : Y → V(d)} {e : OpenPartialHomeomorph Y V(k)} {y : Y}

/-- A local complex chart in the embedded analytic structure. Both
the parametrization and the ambient lift need only be germs. -/
@[expose] def IsEmbeddedChartAt (p : Y → V(d)) (e : OpenPartialHomeomorph Y V(k))
    (y : Y) : Prop :=
  y ∈ e.source ∧ ContDiffAt ℂ ω (p ∘ e.symm) (e y) ∧
    ∃ l : V(d) → V(k), ContDiffAt ℂ ω l (p y) ∧ (l ∘ p) =ᶠ[𝓝 y] e

/-- The locus admitting local embedded complex charts of dimension k. -/
@[expose] def regularBase (p : Y → V(d)) (k : ℕ) : Set Y :=
  {y | ∃ e : OpenPartialHomeomorph Y V(k), IsEmbeddedChartAt p e y}

/-- A chart satisfying the two holomorphicity conditions at one
point satisfies them throughout a neighborhood. -/
theorem IsEmbeddedChartAt.eventually (he : IsEmbeddedChartAt p e y) (hp : Continuous p) :
    ∀ᶠ x in 𝓝 y, IsEmbeddedChartAt p e x := by
  obtain ⟨hy, hd, l, hl, h⟩ := he
  filter_upwards [e.open_source.mem_nhds hy, (e.continuousAt hy).eventually (hd.eventually (by simp)),
    hp.continuousAt.eventually (hl.eventually (by simp)), h.eventuallyEq_nhds] with x hx hx' hx'' he'
  exact ⟨hx, hx', l, hx'', he'⟩

/-- The analytic regular locus is open. -/
theorem isOpen_regularBase (hp : Continuous p) (k : ℕ) : IsOpen (regularBase p k) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨e, he⟩
  exact (he.eventually hp).mono fun _ hx ↦ ⟨e, hx⟩

private theorem HasHolomorphicGerm.parametrization {P : Y → Y}
    (h : HasHolomorphicGerm p P y) (he : IsEmbeddedChartAt p e y) :
    ContDiffAt ℂ ω (p ∘ P ∘ e.symm) (e y) := by
  obtain ⟨H, hH, h⟩ := h
  have hy := he.1
  have hH' : ContDiffAt ℂ ω H ((p ∘ e.symm) (e y)) := by
    simpa only [Function.comp_apply, e.left_inv hy] using hH
  apply (hH'.comp _ he.2.1).congr_of_eventuallyEq
  have hs : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
    simpa only [e.left_inv hy] using (e.continuousAt_symm (e.map_source hy)).tendsto
  exact h.symm.comp_tendsto hs

private theorem HasHolomorphicGerm.lift {P : Y → Y}
    (h : HasHolomorphicGerm p P y) (hc : ContinuousAt P y) (he : IsEmbeddedChartAt p e (P y)) :
    ∃ l : V(d) → V(k), ContDiffAt ℂ ω l (p y) ∧ (l ∘ p) =ᶠ[𝓝 y] (e ∘ P) := by
  obtain ⟨H, hH, h⟩ := h
  obtain ⟨l, hl, hl'⟩ := he.2.2
  have h' : H (p y) = p (P y) := h.eq_of_nhds
  refine ⟨l ∘ H, (show ContDiffAt ℂ ω l (H (p y)) from h'.symm ▸ hl).comp _ hH, ?_⟩
  exact (h.fun_comp l).trans (hl'.comp_tendsto hc)

/-- A holomorphic germ of a self-map gives a holomorphic coordinate
expression between any two compatible local parametrizations. -/
theorem HasHolomorphicGerm.contDiffAt_chart {P : Y → Y}
    (h : HasHolomorphicGerm p P y) (hc : ContinuousAt P y) (he : IsEmbeddedChartAt p e y)
    {g : OpenPartialHomeomorph Y V(m)} (hg : IsEmbeddedChartAt p g (P y)) :
    ContDiffAt ℂ ω (g ∘ P ∘ e.symm) (e y) := by
  obtain ⟨l, hl, hl'⟩ := hg.2.2
  have hy := he.1
  have hl₀ : ContDiffAt ℂ ω l ((p ∘ P ∘ e.symm) (e y)) := by
    simpa only [Function.comp_apply, e.left_inv hy] using hl
  apply (hl₀.comp _ (h.parametrization he)).congr_of_eventuallyEq
  have hs : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
    simpa only [e.left_inv hy] using (e.continuousAt_symm (e.map_source hy)).tendsto
  exact hl'.symm.comp_tendsto (hc.tendsto.comp hs)

variable {Ψ : Flow ℝ Y}

/-- Transport an embedded chart by the inverse time map. -/
theorem IsEmbeddedChartAt.transport (he : IsEmbeddedChartAt p e y)
    (hΨ : ∀ t y, HasHolomorphicGerm p (Ψ t) y) (t : ℝ) :
    IsEmbeddedChartAt p ((Ψ.toHomeomorph t).symm.toOpenPartialHomeomorph.trans e) (Ψ t y) := by
  have hback : Ψ (-t) (Ψ t y) = y := (Ψ.toHomeomorph t).symm_apply_apply y
  have hs : Ψ (-t) (Ψ t y) ∈ e.source := hback.symm ▸ he.1
  refine ⟨⟨mem_univ _, hs⟩, ?_, ?_⟩
  · change ContDiffAt ℂ ω (p ∘ Ψ t ∘ e.symm) (e (Ψ (-t) (Ψ t y)))
    rw [hback]
    exact (hΨ t y).parametrization he
  · have he' : IsEmbeddedChartAt p e (Ψ (-t) (Ψ t y)) := by rwa [hback]
    exact (hΨ (-t) (Ψ t y)).lift (Ψ.continuous_toFun _).continuousAt he'

/-- The descended flow preserves the entire analytic regular locus. -/
theorem mem_regularBase_flow_iff (hΨ : ∀ t y, HasHolomorphicGerm p (Ψ t) y) (t : ℝ) :
    Ψ t y ∈ regularBase p k ↔ y ∈ regularBase p k := by
  constructor
  · rintro ⟨e, he⟩
    have h := he.transport hΨ (-t)
    rw [← Ψ.map_add, neg_add_cancel, Ψ.map_zero_apply] at h
    exact ⟨_, h⟩
  · rintro ⟨e, he⟩
    exact ⟨_, he.transport hΨ t⟩

end LeanGeometry.Kahler
