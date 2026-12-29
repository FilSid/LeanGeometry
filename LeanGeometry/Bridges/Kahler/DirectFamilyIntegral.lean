module

public import LeanGeometry.Bridges.Kahler.DirectFamilyLocal
import Mathlib.Topology.Compactness.Lindelof

/-! # Fiber integration over a holomorphic trivialization

Disjointify the ambient charts arising from a countable cover of the
fixed fiber. The same disjoint pieces on every fiber compute the full
pushforward, including for noncompact model fibers and infinite masses.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory KAWA Filter Function IsManifold Set
open scoped ContDiff Manifold Topology ENNReal

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n d r : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace V(n) X] [ChartedSpace V(r) N]
    [IsManifold I(n) ω X] [IsManifold I(r) ω N]
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (T : OpenPartialHomeomorph (V(d) × N) X)
    {s : Set V(d)} (hs : T.source = s ×ˢ univ)
    (hT : ContMDiffOn (I(d).prod I(r)) I(n) ω T T.source)
    (hR : ContMDiffOn I(n) (I(d).prod I(r)) ω T.symm T.target)
    (Θ : PositiveVolume n X) (Ω : V(d) → PositiveVolume r N)

variable [T2Space N] [SigmaCompactSpace N] {b : ↥(closedForms r N)}
    (hb : IsPositiveForm b)
    [T2Space X] [SigmaCompactSpace X] {w : ↥(closedForms n X)} (hw : IsPositiveForm w)
    (Z : X → V(d)) (hZ : @Measurable X V(d) (borel X) _ Z)
    (hbase : ∀ x ∈ T.target, (T.symm x).1 = Z x)
    {k : ℝ} (hk : 0 < k)
    (hmap : (volume : Measure E(n)).map (euclideanSplit P) =
      ENNReal.ofReal k • ((volume : Measure E(d)).prod (volume : Measure E(r))))

include hs hT hR hZ hbase hk hmap in
private theorem map_family
    (hΩ : ∀ y ∈ s, ∀ (e : Chart r N) v, v ∈ e.val.target →
      (Ω y).density e v = Θ.atlasDensity (directFamilyChart P T e) (T (y,e.val.symm v)))
    (ρ : X → ℝ≥0∞) (hρ : @Measurable X ℝ≥0∞ (borel X) _ ρ) :
    letI : MeasurableSpace X := borel X
    letI : MeasurableSpace N := borel N
    let J := (euclideanModelEquiv d).symm
    let D := (J ⁻¹' s).indicator (fun y ↦ ENNReal.ofReal (k * 2 ^ n / 2 ^ r) *
      ∫⁻ x, ρ (T (J y,x)) ∂hb.measureOfVolume (Ω (J y)))
    Measurable D ∧ (((hw.measureOfVolume Θ).withDensity ρ).restrict T.target).map
      (euclideanModelEquiv d ∘ Z) = (volume : Measure E(d)).withDensity D := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  intro J D
  rcases isEmpty_or_nonempty N with hN | hN
  · have ht : T.target = ∅ := eq_empty_of_forall_notMem fun x _ ↦ hN.false (T.symm x).2
    have hd : D = 0 := by
      simp [D,lintegral_of_isEmpty]
      rfl
    rw [hd,ht,Measure.restrict_empty,Measure.map_zero,withDensity_zero]
    exact ⟨measurable_const,rfl⟩
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact V(r) N
  have : LindelofSpace N := inferInstance
  obtain ⟨u,hu⟩ := isLindelof_univ.indexed_countable_subcover
    (fun x : N ↦ (chartAt V(r) x).source) (fun x ↦ (chartAt V(r) x).open_source)
    (fun x _ ↦ mem_iUnion.mpr ⟨x,mem_chart_source _ _⟩)
  let e := fun i ↦ achart V(r) (u i)
  let U := fun i ↦ (directFamilyChart P T (e i)).source
  let S := disjointed U
  have hm (i : ℕ) : MeasurableSet (S i) :=
    MeasurableSet.disjointed (fun j ↦ (directFamilyChart P T (e j)).open_source.measurableSet) i
  have hd : Pairwise (Disjoint on S) := disjoint_disjointed _
  have hcover : (⋃ i, S i) = T.target := by
    rw [show S = disjointed U from rfl,iUnion_disjointed]
    refine Set.Subset.antisymm (iUnion_subset fun i x hx ↦
      ((mem_directFamilyChart_source P T (e i)).mp hx).1) ?_
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hu (mem_univ (T.symm x).2))
    exact mem_iUnion.mpr ⟨i,(mem_directFamilyChart_source P T (e i)).mpr ⟨hx,hi⟩⟩
  let F := fun i ↦ (J ⁻¹' s).indicator (fun y ↦ ENNReal.ofReal (k * 2 ^ n / 2 ^ r) *
      ∫⁻ x, ((S i).indicator ρ) (T (J y,x)) ∂hb.measureOfVolume (Ω (J y)))
  let μ := (hw.measureOfVolume Θ).withDensity ρ
  let Q := euclideanModelEquiv d ∘ Z
  have hf (i : ℕ) : Measurable (F i) ∧ (μ.restrict (S i)).map Q = volume.withDensity (F i) :=
    directFamily_map_chart P T hs hT hR Θ Ω (e i) hΩ hb hw Z hZ hbase (T (0,u i)) hk hmap
      (S i) (hm i) (disjointed_subset U i) ρ hρ
  have heq : D = fun y ↦ ∑' i, F i y := by
    funext y
    by_cases hy : y ∈ J ⁻¹' s
    · let j := fun x ↦ T (J y,x)
      have hmem (x : N) : (J y,x) ∈ T.source := by rw [hs]; exact ⟨hy,trivial⟩
      have hc : Continuous j :=
        T.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) hmem
      have hm' (i : ℕ) : MeasurableSet (j ⁻¹' S i) := hc.measurable (hm i)
      have hd' : Pairwise (Disjoint on fun i ↦ j ⁻¹' S i) :=
        fun _ _ hne ↦ (hd hne).preimage _
      have hj : j ⁻¹' T.target = univ := univ_subset_iff.mp fun x _ ↦ T.map_source (hmem x)
      have hind (i : ℕ) (x : N) :
          ((S i).indicator ρ) (T (J y,x)) = (j ⁻¹' S i).indicator (ρ ∘ j) x := rfl
      simp only [D, F, indicator_of_mem hy, hind]
      simp_rw [lintegral_indicator (hm' _)]
      rw [ENNReal.tsum_mul_left, ← lintegral_iUnion hm' hd', ← preimage_iUnion, hcover, hj,
        Measure.restrict_univ]
      rfl
    · simp only [D, F, indicator_of_notMem hy, tsum_zero]
  rw [heq]
  refine ⟨Measurable.tsum fun i ↦ (hf i).1, ?_⟩
  have hQ : Measurable Q := (euclideanModelEquiv d).continuous.measurable.comp hZ
  have hsum : (fun y ↦ ∑' i, F i y) = ∑' i, F i := funext fun _ ↦ ENNReal.tsum_apply.symm
  rw [hsum, withDensity_tsum (fun i ↦ (hf i).1), ← hcover,
    Measure.restrict_iUnion hd hm, Measure.map_sum hQ.aemeasurable]
  exact congrArg Measure.sum (funext fun i ↦ (hf i).2)

include hs hT hR hZ hbase hk hmap in
/-- In a holomorphic trivialization over an open base set, every positive
ambient volume induces a family of positive volumes on the fixed fiber.
Its densities have the full complex Jacobian formula. Integrating any
nonnegative measurable weight gives the actual weighted pushforward
on the image of the trivialization, extended by zero off the base set.

The coefficient is fixed by the splitting and is independent of the
open set, the trivialization, the ambient volume and the weight.
The values of the family off the base set play no role. -/
theorem exists_directFamily_of_trivialization :
    ∃ Ω : V(d) → PositiveVolume r N,
      (∀ y ∈ s, ∀ (e : Chart r N) (v : V(r)), v ∈ e.val.target →
        ∀ q : Chart n X, T (y,e.val.symm v) ∈ q.val.source →
          let F := fun p : V(d) × V(r) ↦ q.val (T (p.1,e.val.symm p.2))
          ContDiffAt ℂ ω F (y,v) ∧
            (Ω y).density e v =
              Complex.normSq (fderiv ℂ (F ∘ P) (P.symm (y,v))).toLinearMap.det *
                Θ.density q (F (y,v))) ∧
      ∀ ρ : X → ℝ≥0∞, @Measurable X ℝ≥0∞ (borel X) _ ρ →
        letI : MeasurableSpace X := borel X
        letI : MeasurableSpace N := borel N
        let J := (euclideanModelEquiv d).symm
        let D := (J ⁻¹' s).indicator (fun y ↦ ENNReal.ofReal (k * 2 ^ n / 2 ^ r) *
          ∫⁻ x, ρ (T (J y,x)) ∂hb.measureOfVolume (Ω (J y)))
        Measurable D ∧ (((hw.measureOfVolume Θ).withDensity ρ).restrict T.target).map
          (euclideanModelEquiv d ∘ Z) = (volume : Measure E(d)).withDensity D := by
  classical
  have hm (y : V(d)) (hy : y ∈ s) (x : N) : (y,x) ∈ T.source := by
    rw [hs]
    exact ⟨hy,trivial⟩
  let Γ := fun y ↦ if hy : y ∈ s then directFiberVolume P T hT hR Θ y (hm y hy) else hb.volume
  refine ⟨Γ,?_,map_family P T hs hT hR Θ Γ hb hw Z hZ hbase hk hmap ?_⟩
  · intro y hy e v hv q hq
    simp only [Γ,dite_eq_left hy]
    exact directFiberVolume_density_chart P T e hT hR (hm y hy) Θ hv q hq
  · intro y hy e v hv
    simp only [Γ,dite_eq_left hy]
    exact directFiberVolume_density P T e hT hR (hm y hy) Θ hv

end LeanGeometry.Kahler
