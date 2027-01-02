module

public import LeanGeometry.Ilmanen1995.Theorem1Exhaustion
import LeanGeometry.Ilmanen1995.EmptyMaterialSurface
import Mathlib.Tactic.Positivity

/-! # Theorem 1 for possibly empty material surfaces

Ilmanen (1995), pp. 20–21. The geometric conclusion avoids choosing a
two-plane in the ambient space when the material is empty.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

universe uE

private theorem empty_open_parts {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace Plane M] [ChartedSpace Plane N] [IsEmpty M] [IsEmpty N]
    (U : Set M) (V : Set N) : OpenPartsDiffeomorphic U V := by
  have hU : IsOpen U := by rw [eq_empty_of_isEmpty U]; exact isOpen_empty
  have hV : IsOpen V := by rw [eq_empty_of_isEmpty V]; exact isOpen_empty
  let _ : ChartedSpace Plane ↥U := Opens.instChartedSpace (s := ⟨U, hU⟩)
  let _ : ChartedSpace Plane ↥V := Opens.instChartedSpace (s := ⟨V, hV⟩)
  exact ⟨hU, hV, ⟨⟨Equiv.equivOfIsEmpty _ _, fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩⟩⟩

private theorem empty_parametrization {X E : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsEmpty X] [T2Space X] [SecondCountableTopology X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {ν : ℝ → Measure E} (hzero : ∀ s < 0, ν s = 0) (f : X → E) :
    IsBranchedShrinkerParametrization ν ∅ f := by
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  have hm := hzero (-1) (by norm_num)
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x,
    continuous_of_discreteTopology.isProperMap, by rw [range_eq_empty, hm]; simp, ?_,
    fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x, by simp, ?_,
    fun x ↦ isEmptyElim x, ?_, ?_, ?_, by simp [hm]⟩
  · intro s hs
    rw [range_eq_empty, hzero s hs]
    simp
  · exact (Set.toFinite _).isDiscrete
  · exact (Set.toFinite _).isClosed
  · exact (Set.toFinite _).isDiscrete
  · rw [eq_empty_of_isEmpty (branchLocus f), image_empty]

variable {M : Type*} {E : Type uE} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s, x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hSix : ∀ z : E, ∀ q > 0,
      (∫⁻ w in ball z q, (Nat.card ↥((fun x ↦ F (0, x)) ⁻¹' {w}) : ℝ≥0∞) ∂μHE[2]) ≤
        ENNReal.ofReal (D * Real.pi * q ^ 2))
    (hfin : materialTwiceCappedGenus ∞ (univ : Set M) ≠ ⊤) (hT : 0 < T)
    (k : ℕ → ℝ) (hp : ∀ n, 0 < k n) (hz : Tendsto k atTop (𝓝 0))
    {ν : ℝ → Measure E}
    (hν : ∀ s < 0, (ν s).Regular ∧
      VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale y T (k n)
        (fun u ↦ (smoothFlowArea F hF u).map (fun x ↦ F (u, x))) s) atTop (ν s))

include hImm hProper hFlow hD hSix hfin hT hp hz hν

/-- Theorem 1(i)–(iii) with the given limit, all negative-time measures,
the genus inequality, transverse cuts and their smooth boundary charts.
The same conclusions hold for empty material, even in ambient dimension below two. -/
public theorem theorem1_material_immersion_cuts :
    let G := (materialTwiceCappedGenus ∞ (univ : Set M)).toNat
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ) (Q : Set E) (θ : E → ℝ)
        (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E),
      letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
      let H := fun n x ↦ (k (j n))⁻¹ • (F (T + k (j n) ^ 2 * t n, x) - y)
      StrictMono j ∧ (∀ n, 0 < k (j n)) ∧ Tendsto (k ∘ j) atTop (𝓝 0) ∧
      Tendsto t atTop (𝓝 (-1)) ∧ (∀ n, t n ≤ -1 ∧ T + k (j n) ^ 2 * t n ∈ Ioo 0 T) ∧
      (∀ s < 0, (ν s).Regular ∧
        VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale y T (k (j n))
          (fun u ↦ (smoothFlowArea F hF u).map (fun x ↦ F (u, x))) s) atTop (ν s)) ∧
      IsClosed Q ∧ IsDiscrete Q ∧ Q ⊆ (ν (-1)).support ∧
      (∀ R > 0, (Q ∩ ball 0 R).Finite ∧ ((Q ∩ ball 0 R).ncard : ℝ) ≤
        branchedConcentrationCountConstant D * (R ^ 2 + 1 + 16 * Real.pi * ((G : ℝ) / 2))) ∧
      HasBranchedShrinkerCuts ν Q θ G H f ∧
      materialTwiceCappedGenus ∞ (univ : Set X) ≤ materialTwiceCappedGenus ∞ (univ : Set M) ∧
      (∀ s < 0, ν s = (μHE[2] : Measure E).withDensity
        (fun z ↦ (Nat.card ((fun x ↦ Real.sqrt (-s) • f x) ⁻¹' {z}) : ℝ≥0∞))) ∧
      ∃ cap R r K, (∀ q ∈ Q, 0 < cap q) ∧ IsExcisedMaterialSequence Q cap H f R r K ∧
        (∀ n, ∀ q ∈ Q, (closedBall q (r n q) ∩ closedBall 0 (R n)).Nonempty →
          ∀ ρ ∈ Ioc 0 (r n q), HasAnnularMassAt (ν (-1)) f q ρ) ∧
        ∃ (Y : ℕ → Opens M) (V : ℕ → Opens X)
          (e : ∀ n, Diffeomorph IP IP (Y n) (V n) ∞) (i : ∀ n m, n ≤ m → Y n → Y m),
          IsMaterialImmersionExhaustion ν Q θ H f R r K Y V e i ∧
          ∀ n, ∀ p ∈ frontier (Y n : Set M), ∃ a : OpenPartialHomeomorph M Plane,
            p ∈ a.source ∧ a p = 0 ∧ ContMDiffOn IP IP ∞ a a.source ∧
            ContMDiffOn IP IP ∞ a.symm a.target ∧
            ∀ x ∈ a.source, (x ∈ (Y n : Set M) ↔ 0 < (a x).1) ∧
              (x ∈ closure (Y n : Set M) ↔ 0 ≤ (a x).1) ∧
              (x ∈ frontier (Y n : Set M) ↔ (a x).1 = 0) := by
  intro G
  rcases isEmpty_or_nonempty M with hM | hM
  case inr =>
    obtain ⟨j, t, Q, θ, X, tX, cX, f, hj, hf, hrest⟩ :=
      theorem1_material_immersion_exhaustion_with_ends F hF hImm hProper hFlow y
        hD hSix hfin hT k hp hz hν
    exact ⟨j, t, Q, θ, X, tX, cX, f, hj, hf.scale_pos, hf.scale_tendsto,
      hf.time_tendsto, hf.time_mem, hf.limit, hrest⟩
  have hzero (s : ℝ) (hs : s < 0) : ν s = 0 := by
    obtain ⟨hreg, hv⟩ := hν s hs
    apply hv.unique
    intro g _ _
    simp [parabolicAreaFlowRescale, parabolicAreaRescale, Measure.eq_zero_of_isEmpty]
  have hsmall : ∀ᶠ n in atTop, k n ^ 2 < T := by
    exact (hz.pow 2).eventually (gt_mem_nhds (by simpa using hT : (0 : ℝ) ^ 2 < T))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  let j := fun n : ℕ ↦ N + n
  have hj : StrictMono j := fun _ _ h ↦ Nat.add_lt_add_left h N
  let X := PEmpty.{uE+1}
  let _ : ChartedSpace ℂ X := ChartedSpace.empty ℂ X
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  let f : X → E := fun x ↦ isEmptyElim x
  let H := fun n x ↦ (k (j n))⁻¹ • (F (T + k (j n) ^ 2 * (-1), x) - y)
  obtain ⟨R, r, K, hseq⟩ := exists_excisedMaterialSequence
    (Q := (∅ : Set E)) (cap := fun _ ↦ 1) (F := H) (G := f)
    (by simp) isClosed_empty (by simp) (fun _ x ↦ isEmptyElim x)
    (fun _ ↦ continuous_of_discreteTopology.isProperMap) (fun x ↦ isEmptyElim x)
  have hc : HasBranchedShrinkerCuts ν ∅ (fun _ ↦ 0) G H f :=
    ⟨empty_parametrization hzero f, by rw [materialTwiceCappedGenus_of_isEmpty]; exact zero_le,
      by simp [hzero (-1) (by norm_num)], _, R, r, K, by simp, hseq, fun _ ↦ empty_open_parts _ _⟩
  let Y : ℕ → Opens M := fun _ ↦ ⊥
  let V : ℕ → Opens X := fun _ ↦ ⊥
  let e : ∀ n, Diffeomorph IP IP (Y n) (V n) ∞ := fun _ ↦
    ⟨Equiv.equivOfIsEmpty _ _, fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩
  obtain ⟨i, he⟩ := hseq.exists_inclusions_of_diffeomorphisms hc (Y := Y) (V := V) e
    (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
    (fun _ ↦ empty_open_parts _ _)
  refine ⟨j, fun _ ↦ -1, ∅, fun _ ↦ 0, X, inferInstance, inferInstance, f,
    hj, fun n ↦ hp (j n), hz.comp hj.tendsto_atTop, tendsto_const_nhds, ?_,
    fun s hs ↦ ⟨(hν s hs).1, (hν s hs).2.comp hj.tendsto_atTop⟩,
    isClosed_empty, finite_empty.isDiscrete, empty_subset _, ?_, hc,
    by rw [materialTwiceCappedGenus_of_isEmpty]; exact zero_le, ?_,
    _, R, r, K, by simp, hseq, by simp, Y, V, e, i, he, fun _ p ↦ isEmptyElim p⟩
  · intro n
    have hlt := hN (j n) (Nat.le_add_right _ _)
    exact ⟨le_rfl, by linarith, by linarith [sq_pos_of_pos (hp (j n))]⟩
  · intro L hL
    simp only [empty_inter, finite_empty, ncard_empty, Nat.cast_zero, true_and]
    exact mul_nonneg (branchedConcentrationCountConstant_pos D).le (by positivity)
  · intro s hs
    rw [hzero s hs]
    have hcount : (fun z ↦ (Nat.card ((fun x ↦ Real.sqrt (-s) • f x) ⁻¹' {z}) : ℝ≥0∞)) = 0 := by
      funext z
      simp [eq_empty_of_isEmpty ((fun x ↦ Real.sqrt (-s) • f x) ⁻¹' {z})]
    rw [hcount, withDensity_zero]

end LeanGeometry.Ilmanen1995
