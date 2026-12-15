module

public import LeanGeometry.Ilmanen1995.EmbeddedPartArea
import all LeanGeometry.Ilmanen1995.ComponentDensityLower
import all LeanGeometry.Ilmanen1995.ComponentMassLimit
import all LeanGeometry.Ilmanen1995.LocalComponentSum
import all LeanGeometry.Ilmanen1995.LocalHausdorffConvergence

/-! # Interior Hausdorff convergence for the same sequence of labeled components -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p z : E} {a r b s u δ : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {U : Set E}
    {θ : E → ℝ}
open ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
open scoped Manifold ContDiff
local notation "IP" => 𝓘(ℝ, Plane)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] {X : ℕ → ProperImmersedSurfaceSlice M E}
    {A : ℕ → Fin m → Set M} {t : ℕ → ℝ}
variable [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]

private theorem interior_point_of_sequence [W.Regular] {Z : Measure (SurfaceVarifoldPoint E)}
    [Z.Regular] (hθ : HasIntegralPlaneTangents W θ)
    (hl : ∀ i, (X i).IsComponentLabeling p a (t i) m (A i))
    (hts : Tendsto t atTop (𝓝 s))
    (hv : VagueMeasureTendsto (fun i ↦ (X i).varifold) atTop W)
    (he : ∀ R, 0 < R → Tendsto (fun i ↦ (X i).defectEnergy 1 R) atTop (𝓝 0))
    (j : Fin m)
    (hc : VagueMeasureTendsto (fun i ↦ (X i).partVarifold (A i j)) atTop Z)
    (hz : z ∈ Metric.ball p s) {y : ℕ → E} (hy : ∀ i, y i ∈ (X i).position '' A i j)
    (ht : Tendsto y atTop (𝓝 z)) : z ∈ (surfaceVarifoldMass Z).support := by
  have hd : ∃ d, Tendsto (fun r ↦ (surfaceVarifoldMass W).real (Metric.ball z r) /
      (Real.pi*r^2)) (𝓝[>] 0) (𝓝 d) := by
    by_cases hm : z ∈ (surfaceVarifoldMass W).support
    · exact ⟨_,(hθ z hm).2.1⟩
    exact ⟨0,tendsto_const_nhds.congr' ((IsLocalComponentSum.zero_ratio hm).mono fun _ h ↦ h.symm)⟩
  obtain ⟨d,hd⟩ := hd
  have hhit (r : ℝ) (hr : 0 < r) :
      ∀ᶠ i in atTop, (A i j ∩ (X i).position ⁻¹' Metric.ball z r).Nonempty := by
    filter_upwards [ht.eventually (Metric.ball_mem_nhds _ hr)] with i hi
    obtain ⟨x,hx,heq⟩ := hy i
    exact ⟨x,hx,show (X i).position x ∈ Metric.ball z r from heq.symm ▸ hi⟩
  have h := lower_density_of_hits hl hts hv he j hc hz hhit hd 0 zero_lt_one
  by_contra hn
  obtain ⟨r,hr,hr'⟩ := (h.and (IsLocalComponentSum.zero_ratio hn)).exists
  exact hr.ne' hr'

/-- The actual component images converge in both Hausdorff directions on
each compact observation window strictly inside the limiting open ball.
The same sequence gives unweighted area and marked weak convergence. -/
public theorem ProperImmersedSurfaceSlice.IsComponentLabeling.image_limits
    [W.Regular] {Z : Measure (SurfaceVarifoldPoint E)} [Z.Regular]
    (hθ : HasIntegralPlaneTangents W θ)
    (hl : ∀ i, (X i).IsComponentLabeling p a (t i) m (A i))
    (hts : Tendsto t atTop (𝓝 s))
    (hv : VagueMeasureTendsto (fun i ↦ (X i).varifold) atTop W)
    (he : ∀ R, 0 < R → Tendsto (fun i ↦ (X i).defectEnergy 1 R) atTop (𝓝 0))
    (j : Fin m) (hb : ∀ i, IsClosedEmbedding ((A i j).domRestrict (X i).position))
    (hc : VagueMeasureTendsto (fun i ↦ (X i).partVarifold (A i j)) atTop Z) :
    let D (i : ℕ) := (X i).position '' A i j
    let N := (surfaceVarifoldMass Z).support
    VagueMeasureTendsto (fun i ↦ (μHE[2] : Measure E).restrict (D i)) atTop
      (surfaceVarifoldMass Z) ∧
    ∀ K : Set E, IsCompact K → K ⊆ Metric.ball p s → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      K ∩ D i ⊆ Metric.thickening ε N ∧ K ∩ N ⊆ Metric.thickening ε (D i) := by
  intro D N
  constructor
  · have heq : (fun i ↦ (μHE[2] : Measure E).restrict (D i)) =
        fun i ↦ surfaceVarifoldMass ((X i).partVarifold (A i j)) :=
      funext fun i ↦ ((hl i).image_area j (hb i)).symm
    rw [heq]
    exact hc.surfaceVarifoldMass
  intro K hk hsub ε hε
  have hu : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ y : ℕ → E,
      (∀ i, y i ∈ K ∩ D (φ i)) → ∀ z, Tendsto y atTop (𝓝 z) → z ∈ N := by
    intro φ hφ y hy z hz
    have hz' := hsub (hk.isClosed.mem_of_tendsto hz (.of_forall fun i ↦ (hy i).1))
    exact interior_point_of_sequence (X := X ∘ φ) (A := A ∘ φ) (t := t ∘ φ) hθ
      (fun i ↦ hl (φ i)) (hts.comp hφ) (hv.comp hφ) (fun R hR ↦ (he R hR).comp hφ)
      j (hc.comp hφ) hz' (fun i ↦ (hy i).2) hz
  have hi : ∀ᶠ i in atTop, K ∩ D i ⊆ Metric.thickening ε N := by
    have hh := compact_uniform (A := fun i ↦ K ∩ D i) (D := fun _ ↦ N) N hu
      (fun x hx _ hδ ↦ .of_forall fun _ ↦ ⟨x,Metric.mem_ball_self hδ,hx⟩) hk hε
    filter_upwards [hh] with i h
    exact fun x hx ↦ h ⟨hx.1,hx⟩
  apply hi.and
  refine compact_uniform (A := fun _ ↦ N) (D := D) N ?_ ?_ hk hε
  · intro _ _ _ hy _ hz
    exact Measure.isClosed_support.mem_of_tendsto hz (.of_forall hy)
  intro x hx r hr
  filter_upwards [part_hit j hc hx hr] with i hi
  obtain ⟨y,hy,hy'⟩ := hi
  exact ⟨(X i).position y,hy',y,hy,rfl⟩

end LeanGeometry.Ilmanen1995
