module

public import LeanGeometry.Ilmanen1995.UnitComponentLimits
import all LeanGeometry.Ilmanen1995.UnitComponentLimits
import all LeanGeometry.Ilmanen1995.LabeledMaterialCuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Simultaneous unit limits of nested embedded material cuts -/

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

set_option maxHeartbeats 950000 in
/-- For every sufficiently small fixed outer scale a common strict
subsequence of regular cuts converges component by component. All
components survive at the center and have density one at every point
of their support in the limiting open ball, including at crossings. -/
public theorem ProperImmersedSurfaceSlice.HasNestedMaterialCuts.exists_unit_limits
    [W.Regular] (h : HasNestedMaterialCuts X p m)
    (hv : VagueMeasureTendsto (fun i ↦ (X i).varifold) atTop W)
    (he : ∀ R, 0 < R → Tendsto (fun i ↦ (X i).defectEnergy 1 R) atTop (𝓝 0))
    (hθ : HasIntegralPlaneTangents W θ)
    (hp : p ∈ (surfaceVarifoldMass W).support) (hm : θ p = m)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ s ∈ Icc a (a*2), ∃ V : Fin m → Measure (SurfaceVarifoldPoint E),
      HasEmbeddedComponentSequence X p a s η V ∧ HasLocalUnitComponents W θ p s V := by
  obtain ⟨_,ht,_⟩ := hθ p hp
  rw [hm] at ht
  let d := min η (1 / ((m:ℝ)+1))
  have hd : 0 < d := by unfold d; positivity
  have hd' : (m:ℝ)*d < 1 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right η _) (Nat.cast_nonneg m)).trans_lt ?_
    rw [← mul_div_assoc,mul_one,div_lt_one (by positivity)]
    exact lt_add_one _
  have hb : Real.pi < Real.pi*(1+d) := by linarith only [mul_pos Real.pi_pos hd]
  filter_upwards [self_mem_nhdsWithin,h.component_mass hv ht he,h.embedded_components hv ht he hb]
    with a ha hc hgood
  have hlow := hc.2 (Real.pi/2) (half_lt_self Real.pi_pos) (Real.pi+1) (lt_add_one _)
  obtain ⟨N,hN⟩ := hgood.exists_forall_of_atTop
  let g (i : ℕ) := N+i
  have hg : StrictMono g := fun _ _ hi ↦ Nat.add_lt_add_left hi N
  choose t ht using fun i ↦ (hN (g i) (Nat.le_add_right N i)).1
  choose A hA using fun i ↦ label_cut (ht i)
  obtain ⟨s,hs,τ,hτ,hτs⟩ := (isCompact_Icc (a := a) (b := a*2)).tendsto_subseq
    (x := t) (fun i ↦ Ioo_subset_Icc_self (ht i).1)
  obtain ⟨χ,V,R,hχ,hr,hrr,hc',hw,hw'⟩ :=
    IsComponentLabeling.exists_joint_limit (X := X ∘ (g ∘ τ)) (t := t ∘ τ) (A := A ∘ τ)
      (fun i ↦ hA (τ i)) hτs (hv.comp (hg.comp hτ).tendsto_atTop)
  let ψ := τ ∘ χ
  have hψ : StrictMono ψ := hτ.comp hχ
  have hts : Tendsto (t ∘ ψ) atTop (𝓝 s) := hτs.comp hχ.tendsto_atTop
  let φ := g ∘ ψ
  have hφ : StrictMono φ := hg.comp hψ
  have hU (i j) : IsClosedEmbedding ((A (ψ i) j).domRestrict (X (φ i)).position) ∧
      ∀ z ∈ Metric.closedBall p (t (ψ i)), ∀ s ∈ Ioc (0:ℝ) (t (ψ i)),
        (X (φ i)).area.real (A (ψ i) j ∩ (X (φ i)).position ⁻¹' Metric.ball z s) <
          Real.pi*(1+d)*s^2 := by
    obtain ⟨hr',e,heq⟩ := hA (ψ i)
    rw [heq]
    exact (hN (φ i) (Nat.le_add_right N (ψ i))).2 _ hr' (e j)
  refine ⟨s,hs,V,⟨hr,φ,t ∘ ψ,A ∘ ψ,hφ,hts,fun i ↦ hA (ψ i),
    fun i j ↦ ⟨(hU i j).1,?_⟩,hc'⟩,?_⟩
  · intro z hz s hs
    exact ((hU i j).2 _ hz _ hs).trans_le (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right (min_le_left ..) _) Real.pi_nonneg) (sq_nonneg _))
  refine unit_components_of_counts (X := X ∘ φ) (A := A ∘ ψ) (t := t ∘ ψ)
    (fun i ↦ hA (ψ i)) hts (hv.comp hφ.tendsto_atTop)
    (fun R hR ↦ (he R hR).comp hφ.tendsto_atTop) hc' ⟨hr,R,hrr,hw,hw'⟩ hθ hd hd'
    (fun i j ↦ (hU i j).2) (lt_of_lt_of_le ha hs.1) ?_
  intro j
  filter_upwards [hlow] with r hr'
  filter_upwards [hφ.tendsto_atTop.eventually hr'] with i hi
  obtain ⟨hr'',e,heq⟩ := hA (ψ i)
  dsimp only [Function.comp_apply]
  rw [heq]
  exact (hi _ hr'' (e j)).1.le

end LeanGeometry.Ilmanen1995
