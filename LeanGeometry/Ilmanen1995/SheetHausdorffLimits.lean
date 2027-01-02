module

public import LeanGeometry.Ilmanen1995.EmbeddedLabeledSheets
public import LeanGeometry.Ilmanen1995.EmbeddedPartArea
import all LeanGeometry.Ilmanen1995.LabeledMaterialCuts
import Mathlib.Tactic.Linarith

/-! # From embedded material portions to the sheet measures in (23)

Inside the common graph window the individual approximating images
carry ordinary Hausdorff area. The positions and tangent marks have
the same labels and the same convergent material subsequence.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology ProperImmersedSurfaceSlice
open scoped ContDiff ENNReal Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M]
    [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : ℕ} {p : E} {s : ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {V : Fin m → Measure (SurfaceVarifoldPoint E)}

/-- Each marked limit is realized by a sequence of embedded material
portions with the ordinary Hausdorff area on their images. -/
@[expose] public def HasEmbeddedSheetApproximation
    (S : ℕ → ProperImmersedSurfaceSlice M E) (p : E) (s : ℝ) {m : ℕ}
    (V : Fin m → Measure (SurfaceVarifoldPoint E)) : Prop :=
  ∃ (φ : ℕ → ℕ) (D : ℕ → Fin m → Set M), StrictMono φ ∧
    (∀ n j, IsClosed (D n j) ∧ IsOpen (D n j ∩ (S (φ n)).position ⁻¹' ball p s) ∧
      (S (φ n)).IsEmbeddedMaterialPart (D n j) p (s/4000) (Real.pi*(1+1/100))) ∧
    (∀ j, VagueMeasureTendsto (fun n ↦ (S (φ n)).partVarifold (D n j)) atTop (V j)) ∧
    ∀ j, ∀ f : E → ℝ, Continuous f → tsupport f ⊆ ball p (s/4000) →
      Tendsto (fun n ↦ ∫ z in (S (φ n)).position '' (D n j ∩
        (S (φ n)).position ⁻¹' closedBall p (s/4000)), f z ∂μHE[2])
        atTop (𝓝 (∫ z, f z ∂surfaceVarifoldMass (V j)))

variable [SecondCountableTopology M]

private theorem local_integral {X : ProperImmersedSurfaceSlice M E}
    {D : Set M} (hd : IsClosed D)
    (he : X.IsEmbeddedMaterialPart D p s (Real.pi*(1+1/100)))
    {f : E → ℝ} (hf : tsupport f ⊆ ball p s) :
    (∫ z in X.position '' (D ∩ X.position ⁻¹' closedBall p s), f z ∂μHE[2]) =
      ∫ z, f z ∂surfaceVarifoldMass (X.partVarifold D) := by
  have hc : IsClosed (D ∩ X.position ⁻¹' closedBall p s) := hd.inter (isClosed_closedBall.preimage X.proper.continuous)
  have hmass : surfaceVarifoldMass (X.partVarifold (D ∩ X.position ⁻¹' closedBall p s)) =
      (surfaceVarifoldMass (X.partVarifold D)).restrict (closedBall p s) := by
    ext B hB
    rw [mass_part X _ hB, Measure.restrict_apply hB,
      mass_part X _ (hB.inter measurableSet_closedBall),preimage_inter,inter_assoc,
      inter_comm (X.position ⁻¹' closedBall p s)]
  rw [← mass_partVarifold_of_embedding hc he.1, hmass]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hx (ball_subset_closedBall (hf h))))

variable [T2Space M] [IsManifold IP ∞ M] {θ : E → ℝ} {r δ : ℝ}
    {F : ℝ × M → E} {ρ : ℝ → Measure M} {y : E} {T : ℝ} {k t : ℕ → ℝ}
    {W : Measure (SurfaceVarifoldPoint E)} {ν Λ : Measure E} {C : ℝ} {B : ℝ → ℝ}

/-- Passing to one common tail makes the embedding and area bounds valid
at every index, and identifies all the unmarked local limits as well. -/
public theorem HasUniformSheetEstimates.embedded_approximation
    (h : HasUniformSheetEstimates S W θ p r s δ V)
    (hsel : HasGaussianBlowupSelection F ρ y T k t S W ν Λ C B)
    (hsmall : s * (‖p‖ + s) * (|C| + 1) ≤ 1/10000) :
    HasEmbeddedSheetApproximation S p s V := by
  obtain ⟨φ,D,hφ,hD,hv,he⟩ := h.embedded_limits hsel hsmall
  obtain ⟨N,hN⟩ := he.exists_forall_of_atTop
  let g (n : ℕ) := N+n
  have hg : StrictMono g := fun _ _ h ↦ Nat.add_lt_add_left h _
  have he' (n : ℕ) := hN (g n) (Nat.le_add_right N n)
  refine ⟨φ ∘ g,D ∘ g,hφ.comp hg,
    fun n j ↦ ⟨(hD _ j).1,(hD _ j).2,he' n j⟩,
    fun j ↦ (hv j).comp hg.tendsto_atTop, ?_⟩
  intro j f hf hs
  have hk : HasCompactSupport f :=
    (isCompact_closedBall p (s/4000)).of_isClosed_subset (isClosed_tsupport f)
      (hs.trans ball_subset_closedBall)
  refine (((hv j).surfaceVarifoldMass f hf hk).comp hg.tendsto_atTop).congr' ?_
  exact Eventually.of_forall fun n ↦ (local_integral (hD _ j).1 (he' n j) hs).symm

end LeanGeometry.Ilmanen1995
