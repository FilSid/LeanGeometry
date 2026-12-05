module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Countable native charts of a smooth material surface -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

/-- Native material charts have smooth coordinate changes on their overlap. -/
public theorem contDiffOn_nativeChartTransition
    {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold IP ∞ M]
    (u v : M) :
    let a := chartAt Plane u
    let c := chartAt Plane v
    ContDiffOn ℝ 2 (a.symm.trans c) (a.symm.trans c).source := by
  dsimp only
  let a := chartAt Plane u
  let c := chartAt Plane v
  have hInv : ContMDiffOn IP IP ∞ a.symm a.target := contMDiffOn_chart_symm
  have hForward : ContMDiffOn IP IP ∞ c c.source := contMDiffOn_chart
  have hDom : (a.symm.trans c).source = a.target ∩ a.symm ⁻¹' c.source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
  have hMaps : MapsTo a.symm (a.symm.trans c).source c.source :=
    fun z hz ↦ (hDom ▸ hz).2
  have hSub : (a.symm.trans c).source ⊆ a.target := hDom ▸ inter_subset_left
  exact ((hForward.comp (hInv.mono hSub) hMaps).of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn

/-- Choose a countable family of the very charts of the given smooth
surface, preserving the smooth original chart inverses. A fixed material
point extends each inverse measurably away from its open target. -/
public theorem exists_countable_nativeMaterialCharts
    (M : Type*) [TopologicalSpace M] [SecondCountableTopology M] [Nonempty M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] :
    ∃ (center : ℕ → M) (p : ℕ → Plane → M),
      let a := fun i ↦ chartAt Plane (center i)
      (∀ x, ∃ i, x ∈ (a i).source) ∧
      (∀ i, ContMDiffOn IP IP ∞ (a i).symm (a i).target) ∧
      (∀ i, Measurable (p i)) ∧
      (∀ i, EqOn (p i) (a i).symm (a i).target) ∧
      (∀ i j, ContDiffOn ℝ 2 ((a i).symm.trans (a j)) ((a i).symm.trans (a j)).source) := by
  classical
  let U (x : M) := (chartAt Plane x).source
  have hOpen (x : M) : IsOpen (U x) := (chartAt Plane x).open_source
  have hCover : (univ : Set M) ⊆ ⋃ x, U x := fun x _ ↦
    mem_iUnion.mpr ⟨x,mem_chart_source Plane x⟩
  obtain ⟨center,hCount⟩ := (HereditarilyLindelofSpace.isLindelof (univ : Set M))
    |>.indexed_countable_subcover U hOpen hCover
  let a := fun i ↦ chartAt Plane (center i)
  let x₀ : M := Classical.choice ‹Nonempty M›
  let p (i : ℕ) : Plane → M := (a i).target.piecewise (a i).symm (fun _ ↦ x₀)
  have hInv (i : ℕ) : ContMDiffOn IP IP ∞ (a i).symm (a i).target :=
    contMDiffOn_chart_symm
  have hExp (i : ℕ) : EqOn (p i) (a i).symm (a i).target :=
    fun _ hz ↦ piecewise_eq_of_mem _ _ _ hz
  have hMeas (i : ℕ) : Measurable (p i) :=
    (a i).continuousOn_symm.measurable_piecewise continuousOn_const (a i).open_target.measurableSet
  exact ⟨center, p, (fun x ↦ mem_iUnion.mp (hCount (mem_univ x))), hInv, hMeas, hExp,
    fun i j ↦ contDiffOn_nativeChartTransition (center i) (center j)⟩

section Immersed

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "IE" => 𝓘(ℝ, E)

/-- An intrinsically C³ map stays C³ in each original manifold chart. -/
public theorem contDiffOn_comp_nativeChartInverse
    (F : M → E) (hF : ContMDiff IP IE 3 F) (x : M) :
    ContDiffOn ℝ 3 (F ∘ (chartAt Plane x).symm) (chartAt Plane x).target := by
  have hInv : ContMDiffOn IP IP ∞ (chartAt Plane x).symm (chartAt Plane x).target :=
    contMDiffOn_chart_symm
  exact (hF.comp_contMDiffOn (hInv.of_le (by simp : (3 : ℕ∞ω) ≤ ∞))).contDiffOn

/-- The inverse chart's derivative is invertible, so the coordinate
derivative of an intrinsic immersion is injective at each chart point. -/
public theorem injective_fderiv_comp_nativeChartInverse
    (F : M → E) (hF : ContMDiff IP IE 3 F) (hImm : ∀ w, Injective (mfderiv IP IE F w))
    (x : M) {z : Plane} (hz : z ∈ (chartAt Plane x).target) :
    Injective (fderiv ℝ (F ∘ (chartAt Plane x).symm) z) := by
  let a := chartAt Plane x
  have hInv : ContMDiffOn IP IP ∞ a.symm a.target := contMDiffOn_chart_symm
  have hFor : ContMDiffOn IP IP ∞ a a.source := contMDiffOn_chart
  have hChart : a.MDifferentiable IP IP :=
    ⟨hFor.mdifferentiableOn (by simp),hInv.mdifferentiableOn (by simp)⟩
  have hJF : MDifferentiableAt IP IE F (a.symm z) := (hF (a.symm z)).mdifferentiableAt (by decide)
  have hJInv : MDifferentiableAt IP IP a.symm z := hChart.mdifferentiableAt_symm hz
  have hJ : Injective (mfderiv IP IE (F ∘ a.symm) z) := by
    rw [mfderiv_comp z hJF hJInv]
    exact (hImm _).comp (hChart.symm.mfderiv_injective hz)
  rw [mfderiv_eq_fderiv] at hJ
  intro u v huv
  obtain ⟨u',rfl⟩ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).surjective u
  obtain ⟨v',rfl⟩ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).surjective v
  have he := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((F ∘ a.symm) z)).symm huv
  exact congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) z) (hJ he)

/-- The countable native atlas and its measurable inverse extensions
carry an intrinsically C³ immersion with full rank in their own
coordinates. Smoothness and rank concern only the open chart targets. -/
public theorem exists_countable_nativeMaterialImmersionCharts
    [SecondCountableTopology M] [Nonempty M] [MeasurableSpace M] [BorelSpace M]
    (F : M → E) (hF : ContMDiff IP IE 3 F) (hImm : ∀ x, Injective (mfderiv IP IE F x)) :
    ∃ (center : ℕ → M) (p : ℕ → Plane → M),
      let a := fun i ↦ chartAt Plane (center i)
      (∀ x, ∃ i, x ∈ (a i).source) ∧
      (∀ i, ContMDiffOn IP IP ∞ (a i).symm (a i).target) ∧
      (∀ i, Measurable (p i)) ∧
      (∀ i, EqOn (p i) (a i).symm (a i).target) ∧
      (∀ i j, ContDiffOn ℝ 2 ((a i).symm.trans (a j)) ((a i).symm.trans (a j)).source) ∧
      (∀ i, ContDiffOn ℝ 3 (F ∘ p i) (a i).target) ∧
      ∀ i z, z ∈ (a i).target → Injective (fderiv ℝ (F ∘ p i) z) := by
  obtain ⟨center,p,hCover,hInv,hMeas,hEq,hTrans⟩ := exists_countable_nativeMaterialCharts M
  refine ⟨center,p,hCover,hInv,hMeas,hEq,hTrans,?_,?_⟩
  · intro i
    exact (contDiffOn_comp_nativeChartInverse F hF (center i)).congr
      (fun _ hz ↦ congrArg F (hEq i hz))
  · intro i z hz
    have he : F ∘ p i =ᶠ[𝓝 z] F ∘ (chartAt Plane (center i)).symm :=
      ((chartAt Plane (center i)).open_target.eventually_mem hz).mono fun w hw ↦ congrArg F (hEq i hw)
    rw [he.fderiv_eq]
    exact injective_fderiv_comp_nativeChartInverse F hF hImm (center i) hz

end Immersed

end LeanGeometry.Ilmanen1995
