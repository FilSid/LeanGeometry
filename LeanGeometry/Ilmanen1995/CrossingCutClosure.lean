module

public import LeanGeometry.Ilmanen1995.EmbeddedRegularLocusClosure
public import LeanGeometry.Ilmanen1995.CrossingVolume
import all LeanGeometry.Ilmanen1995.LabeledMaterialCuts

/-! # Excluding a persistent crossing on common regular cuts -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal symmDiff Topology
open ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

section SupportEqFromBallSeparation

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Volume separation test for the two phases on a common cut. -/
public theorem multiplicity_smooth_of_no_thick_sheet_crossing
    (hdim : Module.finrank ℝ E = 3)
    {W : Measure (SurfaceVarifoldPoint E)} [W.Regular]
    {A_tan : Set E} {θ : E → ℝ} {τ : A_tan → SurfacePlane E}
    (hg : HasSurfaceTangentGraph W A_tan θ τ)
    (hθ : HasIntegralPlaneTangents W θ)
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {p : E} {a s : ℝ} {m : ℕ} (hm : 0 < m)
    {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    (hL : HasLocalUnitComponents W θ p s V)
    (hcount : ∀ z ∈ Metric.ball p s, θ z =
      (Nat.card {j // z ∈ (surfaceVarifoldMass (V j)).support} : ℝ))
    (hgr : ∀ j, HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball p s) p)
    {φ : ℕ → ℕ} {t : ℕ → ℝ} {A : ℕ → Fin m → Set M}
    (hV_reg : ∀ j, (V j).Regular)
    (ht : Tendsto t atTop (𝓝 s))
    (hl : ∀ i, (S (φ i)).IsComponentLabeling p a (t i) m (A i))
    (hEmb : ∀ i j, IsClosedEmbedding ((A i j).domRestrict (S (φ i)).position))
    (hPart : ∀ j, VagueMeasureTendsto (fun i ↦ (S (φ i)).partVarifold (A i j)) atTop (V j))
    (hv : VagueMeasureTendsto (fun i ↦ (S (φ i)).varifold) atTop W)
    (he : ∀ R, 0 < R → Tendsto (fun i ↦ (S (φ i)).defectEnergy 1 R) atTop (𝓝 0))
    (hsm : ∀ i, ContMDiff IP 𝓘(ℝ, E) 2 (S i).position)
    (himm : ∀ i x, Injective (mfderiv IP 𝓘(ℝ, E) (S i).position x))
    (hthin : ∀ R > 0, ∀ δ > 0, ∀ᶠ i in atTop, ¬ HasThickSheetCrossing (S (φ i)).position R δ)
    (hsep_all :
      ∀ (e : Fin m → OrthonormalBasis (Fin 3) ℝ E)
        (δ h : Fin m → ℝ) (u : Fin m → Plane → ℝ),
      (∀ j, 0 < δ j ∧ 0 < h j ∧
        frameCylinder (e j) p (δ j) (h j) ⊆ Metric.ball p (s / 2) ∧
        ContDiffOn ℝ ∞ (u j) (Metric.ball (frameCoord (e j) p) (δ j)) ∧
        u j (frameCoord (e j) p) = ⟪p, e j 2⟫_ℝ ∧
        fderiv ℝ (u j) (frameCoord (e j) p) = 0 ∧
        (∀ y ∈ Metric.ball (frameCoord (e j) p) (δ j), |u j y - ⟪p, e j 2⟫_ℝ| ≤ h j / 4) ∧
        (∀ Q : SurfacePlane E,
          HasStrongSurfaceTangent (surfaceVarifoldMass (V j)).support p Q →
            ∀ v : E, ⟪Q.val v, e j 2⟫_ℝ = 0) ∧
        (surfaceVarifoldMass (V j)).support ∩ frameCylinder (e j) p (δ j) (h j) =
          {z ∈ frameCylinder (e j) p (δ j) (h j) | ⟪z, e j 2⟫_ℝ = u j (frameCoord (e j) z)}) →
      ∀ (δ' h' : Fin m → ℝ),
      (∀ j, 0 < δ' j ∧ δ' j ≤ δ j / 2 ∧ 0 < h' j ∧ h' j ≤ h j / 2 ∧
        frameCylinder (e j) p (δ' j) (h' j) ⊆ Metric.ball p (s / 2) ∧
        ∀ y ∈ Metric.ball (frameCoord (e j) p) (δ' j), |u j y - ⟪p, e j 2⟫_ℝ| < h' j / 4) →
      ∀ j,
        ∀ᶠ i in atTop,
          let B_i := Metric.ball p (t i)
          let A₀_i := A i j ∩ (S (φ i)).position ⁻¹' B_i
          let z_bot := frameGraphParam (e j) (fun _ ↦ ⟪p, e j 2⟫_ℝ - 3 * h' j / 4) (frameCoord (e j) p)
          let z_top := frameGraphParam (e j) (fun _ ↦ ⟪p, e j 2⟫_ℝ + 3 * h' j / 4) (frameCoord (e j) p)
          let P_i := connectedComponentIn (B_i \ (S (φ i)).position '' A₀_i) z_bot
          z_top ∉ P_i ∧ B_i ∩ frontier P_i = (S (φ i)).position '' A₀_i) :
    IsMultiplicitySmoothEmbeddedShrinkerAt W θ p ∧ IsSmoothEmbeddedShrinkerAt W p := by
  refine multiplicity_smooth_of_small_cut_quadrants hdim hg hθ hm hL hcount hgr hV_reg
    ht hl hEmb hPart hv he ?_ hsep_all
  intro j₀ j hj η hη
  have hs_pos := hL.1
  apply Eventually.frequently
  filter_upwards [hthin (‖p‖ + 2 * s) (by positivity) η hη,
    ht.eventually (Iio_mem_nhds (show s < 2 * s by linarith)),
    ht.eventually (Ioi_mem_nhds hs_pos)] with i hn ht' hti P Q hp hq
  by_contra! hlarge
  let A₀ (i : ℕ) (l : Fin m) := A i l ∩ (S (φ i)).position ⁻¹' Metric.ball p (t i)
  have hinj (l : Fin m) : InjOn (S (φ i)).position (A₀ i l) :=
    (injOn_iff_injective.mpr (hEmb i l).injective).mono inter_subset_left
  have hdisj : Disjoint (A₀ i j₀) (A₀ i j) := by
    refine disjoint_left.mpr fun x hx hy ↦ ?_
    obtain ⟨_, e_comp, he_comp⟩ := hl i
    have hx₀ : x ∈ A i j₀ := hx.1
    have hx₁ : x ∈ A i j := hy.1
    rw [he_comp j₀] at hx₀
    rw [he_comp j] at hx₁
    obtain ⟨u, hu, rfl⟩ := hx₀
    obtain ⟨v, hv, heq⟩ := hx₁
    have huv : u = v := Subtype.ext heq.symm
    exact (Ne.symm hj) (e_comp.injective (hv.symm.trans (huv ▸ hu)))
  have ho (l : Fin m) : IsOpen (A₀ i l) := IsComponentLabeling.open_part (hl i) l
  have hc (l : Fin m) : IsConnected (A₀ i l) := isConnected_open_part_of_regular_cut (hl i) l
  have hside : HasLocalSheetSides (Metric.ball p (t i)) ((S (φ i)).position '' A₀ i j₀) :=
    hasLocalSheetSides_of_immersion hdim Metric.isOpen_ball (hsm (φ i))
      (injOn_iff_injective.mpr (hEmb i j₀).injective)
      (isCompact_component_of_labeling (hl i) j₀) (ho j₀) inter_subset_left (fun _ h ↦ h.2)
      (fun x _ ↦ himm (φ i) x)
  apply hn
  refine ⟨p, t i, A₀ i j₀, A₀ i j, P, Q, hti,
    ?_, ho j₀, ho j, hc j₀, hc j, hdisj, hinj j₀, hinj j, hp, hq, hlarge, ?_⟩
  · intro z hz
    have hzm : dist z p < t i := hz
    change t i < 2 * s at ht'
    rw [Metric.mem_ball, dist_zero_right]
    have htri := dist_triangle z p (0 : E)
    rw [dist_zero_right, dist_zero_right] at htri
    linarith
  exact common_patch_or_uncountable_crossings hdim (S (φ i))
    (convex_ball p (t i)).isPreconnected (ho j₀) (ho j) (hc j₀) (hc j)
    (hinj j₀) (hinj j) hp hq hside (fun b c ↦ hη.trans (hlarge b c))

end SupportEqFromBallSeparation

end LeanGeometry.Ilmanen1995
