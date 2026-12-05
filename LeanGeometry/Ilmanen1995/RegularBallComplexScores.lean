module

public import LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

/-! # The actual regular ball scores in the Euclidean slit chart -/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology
open scoped ContDiff

local notation "Plane" => ℝ × ℝ

/-- The Euclidean complex chart has target exactly the linear image of
the original product chart target. -/
public theorem mem_materialComplexChart_target_iff {M : Type*} [TopologicalSpace M]
    (a : OpenPartialHomeomorph M Plane) (z : ℂ) :
    z ∈ (materialComplexChart a).target ↔ Complex.equivRealProdCLM z ∈ a.target := by
  rw [materialComplexChart,OpenPartialHomeomorph.trans_target]
  simp

namespace RegularBallCoordinateArrangement

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}

/-- The original material score written in the selected Euclidean complex
chart. No metric on the product of real coordinate lines is used in the
distance comparison for the slit. -/
@[expose] public noncomputable def complexScore (D : RegularBallCoordinateArrangement S y r)
    (j : ℕ) (i : Option (Fin D.n)) (z : ℂ) : ℝ :=
  D.score i ((materialComplexChart (S.charts j)).symm z)

private theorem complexScore_eqOn (D : RegularBallCoordinateArrangement S y r)
    (j : ℕ) (i : Option (Fin D.n)) :
    EqOn (D.complexScore j i) ((D.score i ∘ S.inverse j) ∘ Complex.equivRealProdCLM)
      (materialComplexChart (S.charts j)).target := by
  intro z hz
  have hz' := (mem_materialComplexChart_target_iff (S.charts j) z).1 hz
  change D.score i ((S.charts j).symm (Complex.equivRealProdCLM z)) =
    D.score i (S.inverse j (Complex.equivRealProdCLM z))
  rw [S.inverse_eq j hz']

/-- Score regularity in the native atlas transfers to the round chart
without losing a differentiability order. -/
public theorem contDiffOn_complexScore_of_atlas
    (D : RegularBallCoordinateArrangement S y r)
    (j : ℕ) (i : Option (Fin D.n)) {n : ℕ∞ω}
    (h : ContDiffOn ℝ n (D.score i ∘ S.inverse j) (S.charts j).target) :
    ContDiffOn ℝ n (D.complexScore j i) (materialComplexChart (S.charts j)).target := by
  apply ContDiffOn.congr _ (D.complexScore_eqOn j i)
  exact h.comp Complex.equivRealProdCLM.contDiff.contDiffOn
    (fun z hz ↦ (mem_materialComplexChart_target_iff _ z).mp hz)

/-- The scores used to choose the actual level arrangement are C¹ in the
round coordinates of the same material chart. -/
public theorem contDiffOn_complexScore (D : RegularBallCoordinateArrangement S y r)
    (j : ℕ) (i : Option (Fin D.n)) :
    ContDiffOn ℝ 1 (D.complexScore j i) (materialComplexChart (S.charts j)).target :=
  D.contDiffOn_complexScore_of_atlas j i (D.smooth_score i j)

private theorem fderiv_complexScore (D : RegularBallCoordinateArrangement S y r)
    (j : ℕ) (i : Option (Fin D.n)) {z : ℂ}
    (hz : z ∈ (materialComplexChart (S.charts j)).target) :
    fderiv ℝ (D.complexScore j i) z =
      (fderiv ℝ (D.score i ∘ S.inverse j) (Complex.equivRealProdCLM z)).comp
        (Complex.equivRealProdCLM : ℂ →L[ℝ] Plane) := by
  have hz' := (mem_materialComplexChart_target_iff (S.charts j) z).mp hz
  have hNear : D.complexScore j i =ᶠ[𝓝 z]
      (D.score i ∘ S.inverse j) ∘ Complex.equivRealProdCLM :=
    ((materialComplexChart (S.charts j)).open_target.eventually_mem hz).mono
      fun _ h ↦ D.complexScore_eqOn j i h
  have hd := ((D.smooth_score i j).contDiffAt ((S.charts j).open_target.mem_nhds hz'))
    |>.differentiableAt one_ne_zero
  exact hNear.fderiv_eq.trans
    ((hd.hasFDerivAt.comp z Complex.equivRealProdCLM.toContinuousLinearMap.hasFDerivAt).fderiv)

private theorem source_and_readout {M : Type*} [TopologicalSpace M]
    (a : OpenPartialHomeomorph M Plane) {z : ℂ} (hz : z ∈ (materialComplexChart a).target) :
    (materialComplexChart a).symm z ∈ a.source ∧
      a ((materialComplexChart a).symm z) = Complex.equivRealProdCLM z := by
  have ht := (mem_materialComplexChart_target_iff a z).mp hz
  exact ⟨a.map_target ht,a.right_inv ht⟩

private theorem injective_precompose_complex :
    Injective ((Complex.equivRealProdCLM : ℂ →L[ℝ] Plane).lcomp (W := ℝ)) := by
  intro A B h
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨z,rfl⟩ := Complex.equivRealProdCLM.surjective w
  exact DFunLike.congr_fun h z

/-- Regularity at an actual active score is preserved by the invertible
real-linear change into the Euclidean slit chart. -/
public theorem fderiv_complexScore_ne_zero (D : RegularBallCoordinateArrangement S y r)
    (j : ℕ) (i : Option (Fin D.n)) {z : ℂ}
    (hz : z ∈ (materialComplexChart (S.charts j)).target) (hi : D.complexScore j i z = 0) :
    fderiv ℝ (D.complexScore j i) z ≠ 0 := by
  obtain ⟨hx,hRead⟩ := source_and_readout (S.charts j) hz
  have h := D.regular j _ hx i hi
  rw [hRead] at h
  rw [D.fderiv_complexScore j i hz]
  let A := (Complex.equivRealProdCLM : ℂ →L[ℝ] Plane).lcomp
    (W := ℝ)
  intro hz0
  apply h
  exact injective_precompose_complex (hz0.trans A.map_zero.symm)

/-- Independence of two actual active rows is also preserved in the round
chart, with the same order of the two score labels. -/
public theorem linearIndependent_fderiv_complexScores (D : RegularBallCoordinateArrangement S y r)
    (j : ℕ) {i k : Option (Fin D.n)} (hik : i ≠ k) {z : ℂ}
    (hz : z ∈ (materialComplexChart (S.charts j)).target)
    (hi : D.complexScore j i z = 0) (hk : D.complexScore j k z = 0) :
    LinearIndependent ℝ ![fderiv ℝ (D.complexScore j i) z, fderiv ℝ (D.complexScore j k) z] := by
  obtain ⟨hx,hRead⟩ := source_and_readout (S.charts j) hz
  have h := D.crossing j _ hx i k hik hi hk
  rw [hRead] at h
  let A := (Complex.equivRealProdCLM : ℂ →L[ℝ] Plane).lcomp (W := ℝ)
  have hMap := h.map' A (LinearMap.ker_eq_bot.mpr injective_precompose_complex)
  rw [D.fderiv_complexScore j i hz,D.fderiv_complexScore j k hz]
  have hPair {a b : Plane →L[ℝ] ℝ} : A ∘ ![a,b] = ![A a,A b] := by
    funext t
    fin_cases t <;> rfl
  rw [hPair] at hMap
  exact hMap

/-- The zeros of any pulled-back score remain actual points of the
original material graph. -/
public theorem complexScore_zero_mem_graph (D : RegularBallCoordinateArrangement S y r)
    (j : ℕ) (i : Option (Fin D.n)) {z : ℂ} (hi : D.complexScore j i z = 0) :
    (materialComplexChart (S.charts j)).symm z ∈ D.graph :=
  mem_iUnion.mpr ⟨i,hi⟩

end RegularBallCoordinateArrangement

end LeanGeometry.Ilmanen1995
