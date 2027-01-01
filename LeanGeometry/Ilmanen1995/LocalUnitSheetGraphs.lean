module

public import LeanGeometry.Ilmanen1995.LocalUnitSheets
public import LeanGeometry.Ilmanen1995.UnitComponentSmoothGraphs
import all LeanGeometry.Ilmanen1995.UnitComponentArea
import all LeanGeometry.Ilmanen1995.StrongTangentAreaDensity

/-! # Area and smoothness for sheets that need not all pass through the center -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p z : E} {a η : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {U : Set E}

variable {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}

/-- On the inner ball the mass of every component is precisely
Euclidean Hausdorff area on its own support, with no weight. -/
public theorem HasLocalUnitSheets.area (h : HasLocalUnitSheets W θ p a η V)
    (hg : HasSurfaceTangentGraph W A θ τ) (j : Fin m) :
    (surfaceVarifoldMass (V j)).restrict (Metric.ball p a) =
      (μHE[2] : Measure E).restrict ((surfaceVarifoldMass (V j)).support ∩ Metric.ball p a) := by
  obtain ⟨_,hA,_,_,hsub,_,_,_,hν,hf,_,ht,_,hμ,_⟩ := hg
  let σ := (μHE[2] : Measure E).restrict A
  let := h.2.1.1 j
  let := isFiniteMeasureOnCompacts_surfaceVarifoldMass (V j)
  let : IsFiniteMeasureOnCompacts σ := hf
  have htan (y : A) : HasStrongSurfaceTangent A y.val (τ y) := by
    intro ε hε
    filter_upwards [((ht y).1 (τ y)).mpr rfl ε hε] with z hz hza using hz (hsub hza)
  have hu := ae_unit_area_density_of_strong_tangent hA (fun x hx ↦ ⟨_,htan ⟨x,hx⟩⟩)
  have ha : surfaceVarifoldMass (V j) ≪ σ := by
    have hm : surfaceVarifoldMass (V j) ≤ surfaceVarifoldMass W :=
      Measure.map_mono (h.2.1.le j) measurable_fst
    rw [hμ] at hm
    exact hm.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have hd := (h.2.2.1 j).2.2
  rw [area_of_unit_density ha hu Metric.isOpen_ball.measurableSet hd]
  unfold σ
  rw [hν,Measure.restrict_restrict_of_subset]
  exact inter_subset_left.trans (h.2.1.support_subset j)

omit [BorelSpace E] in
/-- Inside `B_s(p)`, the support of the total reference measure `W` is the
union of the supports of the `m` unit-density component limits `V j`. -/
public theorem HasLocalUnitSheets.support_inter_ball
    {W : Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ} {p : E} {s : ℝ} {m : ℕ}
    {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    (hc : HasLocalUnitSheets W θ p s η V) :
    (surfaceVarifoldMass W).support ∩ Metric.ball p s =
      ⋃ j, (surfaceVarifoldMass (V j)).support ∩ Metric.ball p s := by
  ext z
  simp only [mem_inter_iff, mem_iUnion]
  constructor
  · rintro ⟨hzW, hzb⟩
    obtain ⟨j, hj⟩ := (hc.2.2.2 z hzb).1.mp hzW
    exact ⟨j, hj, hzb⟩
  · rintro ⟨j, hj, hzb⟩
    exact ⟨(hc.2.2.2 z hzb).1.mpr ⟨j, hj⟩, hzb⟩

/-- Every interior support point `z ∈ N_j ∩ B_s(p)` of each individual
unit-density component limit `V j` admits a smooth `C^∞` embedded projected
self-shrinker graph patch inside `B_s(p)`, even at transverse crossings of `W`. -/
public theorem HasLocalUnitSheets.smooth_graph
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ}
    {τ : A → SurfacePlane E} {p : E} {s : ℝ} {m : ℕ}
    {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    (hc : HasLocalUnitSheets W θ p s η V)
    (hg : HasSurfaceTangentGraph W A θ τ) (j : Fin m)
    {z : E} (hz : z ∈ (surfaceVarifoldMass (V j)).support ∩ Metric.ball p s) :
    HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball p s) z := by
  have hZ : IsWeakStaticSurfaceShrinkerOn (V j) (Metric.ball p s) := (hc.2.2.1 j).2.1
  have hl : (V j).restrict (Prod.fst ⁻¹' Metric.ball p s) ≤ W :=
    Measure.restrict_le_self.trans (hc.2.1.le j)
  have harea : (surfaceVarifoldMass (V j)).restrict (Metric.ball p s) =
      ENNReal.ofReal 1 •
        (μHE[2] : Measure E).restrict ((surfaceVarifoldMass (V j)).support ∩ Metric.ball p s) := by
    rw [ENNReal.ofReal_one, one_smul]
    exact hc.area hg j
  obtain ⟨U, p', V', G, K, hj, hzU, hUU₀, hK, hjK, hw, hsm, hs, htan, hMass, hMark, _⟩ :=
    hZ.exists_smooth_chart_of_submeasure Metric.isOpen_ball hg hl hz zero_lt_one
      (hc.2.2.1 j).2.2 harea
  rw [ENNReal.ofReal_one, one_smul] at hMass hMark
  exact ⟨U, p', V', G, K, hj, hzU, hUU₀, hK, hjK, hw, hsm, hs, htan, hMass, hMark⟩

end LeanGeometry.Ilmanen1995
