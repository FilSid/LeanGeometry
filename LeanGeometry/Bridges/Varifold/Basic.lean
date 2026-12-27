module

public import LeanGeometry.Bridges.Grassmannian.PaperLib
public import LeanGeometry.GMT.Varifold.Basic
public import PaperLib.MeasureTheory.Geometric.Varifold

/-! # Position and projection measures in PaperLib -/

namespace LeanGeometry.Compat

open MeasureTheory Set GMT.Varifold
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {m : ℕ}

/-- Replace each plane by its orthogonal projection, keeping its position. -/
@[expose] public noncomputable def toPaperLib (V : Measure (E × OpenGA.Grassmannian E m)) :
    Measure (E × (E →L[ℝ] E)) :=
  V.map fun p ↦ (p.1, p.2.projection)

public theorem measurable_position_projection :
    Measurable (fun p : E × OpenGA.Grassmannian E m ↦ (p.1, p.2.projection)) :=
  measurable_fst.prodMk (OpenGA.Grassmannian.continuous_projection.measurable.comp measurable_snd)

public theorem toPaperLib_apply (V : Measure (E × OpenGA.Grassmannian E m)) {A : Set E}
    (hA : MeasurableSet A) :
    toPaperLib V (A ×ˢ projectionGrassmannian E m) = weight V A := by
  rw [toPaperLib, Measure.map_apply measurable_position_projection
    (hA.prod measurableSet_projectionGrassmannian), weight_apply V hA]
  congr 1
  ext p
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (projectionGrassmannianEquiv E m p.2).property⟩⟩

public theorem toPaperLib_weight (V : Measure (E × OpenGA.Grassmannian E m)) :
    varifoldWeight m (toPaperLib V) = weight V := by
  ext A hA
  rw [varifoldWeight_apply _ hA, toPaperLib_apply V hA]

public theorem toPaperLib_varifold [OpensMeasurableSpace E] {U : Set E} {V : Measure (E × OpenGA.Grassmannian E m)}
    (h : IsOn U V) : IsVarifoldOn m U (toPaperLib V) := by
  refine ⟨h.1, ?_, fun K hK hKU ↦ by
    rw [toPaperLib_apply V hK.measurableSet]; exact h.2.2 K hK hKU⟩
  rw [toPaperLib, Measure.map_apply measurable_position_projection
    (h.1.measurableSet.prod measurableSet_projectionGrassmannian).compl]
  have hz := h.2.1
  rw [weight_apply V h.1.measurableSet.compl] at hz
  apply measure_mono_null _ hz
  intro p hp hx
  exact hp ⟨hx, (projectionGrassmannianEquiv E m p.2).property⟩

end LeanGeometry.Compat
