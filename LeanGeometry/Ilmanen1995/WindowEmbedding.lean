module

public import LeanGeometry.Ilmanen1995.WindowParts
import all LeanGeometry.Ilmanen1995.MaterialComponents
import all LeanGeometry.Ilmanen1995.ComponentAreaLower
import all LeanGeometry.Ilmanen1995.LocalMultiplicityCriterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Embedded closed disks from two good regular cuts

The binding area estimate need hold only for centers in the *open*
outer cut. A second distinct regular cut gives a strictly smaller
closed one. Its boundary points are interior to their outer sheets.
-/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function Set MeasureTheory Topology Metric
open scoped ContDiff Manifold

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [BorelSpace E] {S : ProperImmersedSurfaceSlice M E} {y : E} {r t a η : ℝ} {n m : ℕ}

local notation "cut" => S.position ⁻¹' closedBall y r

/-- A regular material cut embedding each entire closed component,
with the near-unit estimate on its actual restricted area. -/
@[expose] public def IsWindowCut (S : ProperImmersedSurfaceSlice M E)
    (y : E) (a r η : ℝ) (n : ℕ) : Prop :=
  S.IsCoveringMaterialCut y a r n ∧
  ∀ c : ConnectedComponents ↥(S.position ⁻¹' closedBall y r),
    IsClosedEmbedding ((materialComponent c).domRestrict S.position) ∧
      ∀ z ∈ closedBall y r, ∀ b ∈ Ioc (0:ℝ) r,
        S.area.real (materialComponent c ∩ S.position ⁻¹' ball z b) < Real.pi*(1+η)*b^2

omit [SecondCountableTopology M] [IsManifold IP ∞ M] in
public theorem IsCoveringMaterialCut.window_of_outer
    (h : S.IsCoveringMaterialCut y a r n) (h' : S.IsCoveringMaterialCut y a t m)
    (hrt : r < t) (hη : η < 1)
    (hb : ∀ d : ConnectedComponents ↥(S.position ⁻¹' closedBall y t),
      ∀ z ∈ ball y t, ∀ b > (0:ℝ),
        S.area.real (materialComponent d ∩ S.position ⁻¹' ball z b) < Real.pi*(1+η)*b^2) :
    S.IsWindowCut y a r η n := by
  have hi : (cut) ⊆ S.position ⁻¹' closedBall y t := preimage_mono
    (closedBall_subset_closedBall hrt.le)
  refine ⟨h,fun c ↦ ?_⟩
  let d := (continuous_inclusion hi).connectedComponentsMap c
  let U := materialComponent d ∩ S.position ⁻¹' ball y t
  let _ := h'.2.2.1.2.1
  have ho : IsOpen U := component_open d
  have hsub : materialComponent c ⊆ U := by
    refine subset_inter (component_mono hi c) ?_
    rintro _ ⟨x,_,rfl⟩
    exact closedBall_subset_ball hrt x.property
  have hmass (A : Set M) (hA : A ⊆ materialComponent d)
      (z : E) (hz : z ∈ ball y t) (b : ℝ) (hb' : 0 < b) :
      S.area.real (A ∩ S.position ⁻¹' ball z b) < Real.pi*(1+η)*b^2 := by
    have hf := ne_top_of_le_ne_top (material_mass_ne_top (S := S) z b)
      (measure_mono (show materialComponent d ∩ S.position ⁻¹' ball z b ⊆
        S.position ⁻¹' ball z b from inter_subset_right))
    exact (measureReal_mono (inter_subset_inter_left _ hA) hf).trans_lt (hb d z hz b hb')
  have hinj : InjOn S.position (materialComponent c) := by
    intro x hx z hz he
    by_contra hne
    have htwo := card_ge_two_of_collision (hsub hx) (hsub hz) hne he.symm
    have hx' : S.position x ∈ ball y t := (hsub hx).2
    obtain ⟨b,hb',hsub'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx')
    have hd := S.tendsto_normalized_mass_on_open (S.position x) ho hb'
      (component_compact_inside d hsub')
    have hlim : (Nat.card ↥(U ∩ S.position ⁻¹' {S.position x}) : ℝ) ≤ 1+η := by
      apply le_of_tendsto hd
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : 0 < s := hs
      apply (div_le_iff₀ (by positivity : 0 < Real.pi*s^2)).mpr
      exact (hmass U inter_subset_left _ hx' s hs').le.trans (le_of_eq (by ring))
    linarith only [htwo,hlim,hη]
  let _ := isCompact_iff_compactSpace.mp (component_compact c)
  exact ⟨(S.proper.continuous.comp continuous_subtype_val).isClosedEmbedding hinj.injective,
    fun z hz b hb' ↦ hmass _ (component_mono hi c) _ (closedBall_subset_ball hrt hz) b hb'.1⟩

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
