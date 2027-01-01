module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchPieces

/-! # Partitions of the branch by ordinary power charts -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Set KAWA MulAction MeasureTheory Filter Function
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)
    (D : Submodule ℂ (Fin (m + 1) → ℂ)) (B : D ≃L[ℂ] (Fin m → ℂ))

local notation "E" => (Fin (m + 1) → ℂ)
local notation "V" => (Fin m → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E C.ρ)

/-- A partition of the ordinary branch by inverse charts gives representatives
on the reflecting hyperplane in the prescribed tangent coordinates. -/
theorem exists_branchPieces_of_partition
    (hD : letI := C.finite
      D ∈ (σ).reflectingHyperplanes)
    (P : ℕ → C.BranchPowerChart D) (W : ℕ → Set V)
    (hm : ∀ i, MeasurableSet (W i)) (hu : ∀ i, ∀ p ∈ W i, (B.symm p : E) ∈ (P i).U)
    (hd : Pairwise (Disjoint on fun i ↦ (fun p ↦ (P i).chart.symm (B.symm p : E)) '' W i))
    (hc : (⋃ i, (fun p ↦ (P i).chart.symm (B.symm p : E)) '' W i) =
      C.branch D ∩ ⋃ R : C.BranchPowerChart D, R.chart.source) :
    ∃ T : C.BranchPieces D B, T.chart = P ∧ T.piece = W := by
  let π := fun p : V ↦ C.proj (B.symm p : E)
  have he (i : ℕ) (p : V) (hp : p ∈ W i) : (P i).chart.symm (B.symm p : E) = π p :=
    (P i).chart_symm_apply_of_mem (B.symm p) (hu i p hp)
  have hi (i : ℕ) : (fun p ↦ (P i).chart.symm (B.symm p : E)) '' W i = π '' W i :=
    image_congr (he i)
  simp only [hi] at hd hc
  rw [← image_iUnion] at hc
  have hcov (R : C.BranchPowerChart D) (p : V) (hp : (B.symm p : E) ∈ R.U) :
      ∃ y ∈ ⋃ i, W i, π y = π p := by
    change π p ∈ π '' (⋃ i, W i)
    rw [hc]
    exact ⟨⟨_, ⟨R.subset hp, (B.symm p).property⟩, rfl⟩,
      mem_iUnion.mpr ⟨R, mem_image_of_mem _ hp⟩⟩
  refine ⟨⟨W, P, hm, fun _ _ h ↦ (hd h).of_image, hu, ?_, ?_, hcov⟩, rfl, rfl⟩
  · intro p hp q hq hpq
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    obtain ⟨j, hj⟩ := mem_iUnion.mp hq
    have hij : i = j := by
      by_contra hne
      exact disjoint_left.mp (hd hne) (mem_image_of_mem π hi) ⟨q, hj, hpq.symm⟩
    subst j
    exact ((P i).bijOn_chart_symm_branch B hD).injOn (hu i p hi) (hu i q hj)
      ((he i p hi).trans (hpq.trans (he i q hj).symm))
  · let μ : Measure D := (MeasureTheory.volume : Measure V).map B.symm
    let : μ.IsAddHaarMeasure := B.symm.isAddHaarMeasure_map MeasureTheory.volume
    have h := ae_of_ae_map B.symm.continuous.measurable.aemeasurable
      (C.ae_exists_branchPowerChart D μ hD)
    filter_upwards [h] with p hp hz
    obtain ⟨R, hR, -⟩ := (hp hz).2.2 univ univ_mem
    exact hcov R p hR

variable {C D B}

/-- The images of the pieces under their inverse charts partition the part
of the branch covered by ordinary power charts. -/
theorem BranchPieces.partition (T : C.BranchPieces D B)
    (hD : letI := C.finite
      D ∈ (σ).reflectingHyperplanes) :
    Pairwise (Disjoint on fun i ↦
      (fun p ↦ (T.chart i).chart.symm (B.symm p : E)) '' T.piece i) ∧
    (⋃ i, (fun p ↦ (T.chart i).chart.symm (B.symm p : E)) '' T.piece i) =
      C.branch D ∩ ⋃ R : C.BranchPowerChart D, R.chart.source := by
  let π := fun p : V ↦ C.proj (B.symm p : E)
  have hi (i : ℕ) : (fun p ↦ (T.chart i).chart.symm (B.symm p : E)) '' T.piece i =
      π '' T.piece i :=
    image_congr fun p hp ↦ (T.chart i).chart_symm_apply_of_mem (B.symm p) (T.mem i p hp)
  simp only [hi, ← image_iUnion]
  refine ⟨?_, (T.bijOn hD).image_eq⟩
  intro i j hij
  refine disjoint_image_image fun p hp q hq he ↦ ?_
  have hpq := T.inj (mem_iUnion.mpr ⟨i, hp⟩) (mem_iUnion.mpr ⟨j, hq⟩) he
  exact disjoint_left.mp (T.disjoint hij) hp (hpq.symm ▸ hq)

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
