module

public import LeanGeometry.Ilmanen1995.CutCrossing
import all LeanGeometry.Ilmanen1995.CountableSheetContact

/-! # A uniform volume bound for the four sectors at a sheet crossing -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal symmDiff

/-- Two disjoint connected open patches in a common cut, with the
material map injective on each patch.
All four sectors have volume greater than `δ` in the cut. The patches
share an open part or have uncountably many true changes of side. -/
@[expose] public def HasThickSheetCrossing
    {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : M → E) (R : ℝ) (δ : ℝ≥0∞) : Prop :=
  ∃ (p : E) (r : ℝ) (A C : Set M) (P Q : Set E),
    0 < r ∧ Metric.ball p r ⊆ Metric.ball (0 : E) R ∧
    IsOpen A ∧ IsOpen C ∧ IsConnected A ∧ IsConnected C ∧ Disjoint A C ∧
    InjOn f A ∧ InjOn f C ∧ Metric.ball p r ∩ frontier P = f '' A ∧
    Metric.ball p r ∩ frontier Q = f '' C ∧
    (∀ i j, δ < (volume : Measure E) (Metric.ball p r ∩ (sheetSide P i ∩ sheetSide Q j))) ∧
    ((∃ U, IsOpen U ∧ (U ∩ f '' A).Nonempty ∧ U ∩ f '' A ⊆ f '' C) ∨
     (∃ U, IsOpen U ∧ (U ∩ f '' C).Nonempty ∧ U ∩ f '' C ⊆ f '' A) ∨
     ¬ (sheetCrossings (f '' A) Q ∪ sheetCrossings (f '' C) P).Countable)

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- A positive-volume crossing cut has uncountably many double values
in its ambient window, including in the common-patch alternative. -/
public theorem HasThickSheetCrossing.not_countable_double_values
    {R : ℝ} {δ : ℝ≥0∞} {f : M → E} (hc : Continuous f) (h : HasThickSheetCrossing f R δ) :
    ¬ {z ∈ Metric.ball (0 : E) R | ∃ a b, a ≠ b ∧ f a = z ∧ f b = z}.Countable := by
  obtain ⟨p, r, A, C, P, Q, _, hsub, hoA, hoC, _, _, hdis, hiA, hiC, hP, hQ, _, hcross⟩ := h
  intro hct
  have hA : f '' A ⊆ Metric.ball p r := hP ▸ inter_subset_left
  have hC : f '' C ⊆ Metric.ball p r := hQ ▸ inter_subset_left
  have hD : (f '' A ∩ f '' C).Countable := by
    apply hct.mono
    rintro z ⟨⟨a, ha, he⟩, b, hb, he'⟩
    exact ⟨hsub (hA ⟨a, ha, he⟩), a, b, fun heq ↦ disjoint_left.mp hdis ha (heq.symm ▸ hb), he, he'⟩
  have hpatch {X Y : Set M} (ho : IsOpen X) (hi : InjOn f X)
      (hd : (f '' X ∩ f '' Y).Countable)
      (hh : ∃ U, IsOpen U ∧ (U ∩ f '' X).Nonempty ∧ U ∩ f '' X ⊆ f '' Y) : False := by
    obtain ⟨U, hu, ⟨_, hz, a, ha, rfl⟩, hs⟩ := hh
    have hct' : (X ∩ f ⁻¹' U).Countable :=
      MapsTo.countable_of_injOn (f := f) (t := f '' X ∩ f '' Y)
        (fun x hx ↦ ⟨⟨x, hx.1, rfl⟩, hs ⟨hx.2, x, hx.1, rfl⟩⟩) (hi.mono inter_subset_left) hd
    obtain ⟨V, _, hv, ⟨z, hzv, hn⟩, _⟩ := exists_connected_deleted_nhd
      (show 1 < Module.finrank ℝ Plane by simp) hct'
      ((ho.inter (hu.preimage hc)).mem_nhds (show a ∈ X ∩ f ⁻¹' U from ⟨ha, hz⟩))
    exact hn (hv hzv)
  rcases hcross with h | h | h
  · exact hpatch hoA hiA hD h
  · exact hpatch hoC hiC (inter_comm _ _ ▸ hD) h
  apply h
  apply hD.mono
  have hfront {X U : Set E} {z : E} (h : z ∈ sheetCrossings X U) : z ∈ frontier U := by
    rw [frontier_eq_closure_inter_closure]
    exact ⟨closure_mono (inter_subset_right.trans interior_subset) h.2.1,
      closure_mono (inter_subset_right.trans interior_subset) h.2.2⟩
  rintro z (h | h)
  · exact ⟨h.1, hQ ▸ (show z ∈ Metric.ball p r ∩ frontier Q from ⟨hA h.1, hfront h⟩)⟩
  exact ⟨hP ▸ (show z ∈ Metric.ball p r ∩ frontier P from ⟨hC h.1, hfront h⟩), h.1⟩

end LeanGeometry.Ilmanen1995
