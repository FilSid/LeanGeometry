module

public import LeanGeometry.Ilmanen1995.WeakStaticShrinkerLimit
public import LeanGeometry.Ilmanen1995.VagueCompactness
import Mathlib.Topology.UrysohnsLemma

/-! # A Radon position–plane limit of the low-defect slices -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "mod" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [IsManifold mod ∞ M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- The compact plane factor and vague convergence of the spatial weights
supply Radon compactness for the actual position–plane measures. Along
a subsequence the static weak equation passes to the limit, and its
weight is the same prescribed Radon spatial limit. -/
public theorem exists_radon_weakStaticSurfaceShrinker_of_low_defect_slices
    (S : ℕ → ProperImmersedSurfaceSlice M E) (τ : ℕ → ℝ) (ν : Measure E)
    (hν : ν.Regular)
    (hMass : VagueMeasureTendsto (fun j ↦ (S j).area.map (S j).position) atTop ν)
    (hτ : Tendsto τ atTop (𝓝 1))
    (hDefect : ∀ R : ℝ, 0 < R →
      Tendsto (fun j ↦ (S j).defectLIntegral (τ j) R) atTop (𝓝 0)) :
    ∃ (W : Measure (SurfaceVarifoldPoint E)) (φ : ℕ → ℕ), StrictMono φ ∧ W.Regular ∧
      VagueMeasureTendsto (fun j ↦ (S (φ j)).varifold) atTop W ∧
      surfaceVarifoldMass W = ν ∧ IsWeakStaticSurfaceShrinker W := by
  have hMass' : VagueMeasureTendsto (fun j ↦ surfaceVarifoldMass (S j).varifold) atTop ν := by
    simpa only [ProperImmersedSurfaceSlice.surfaceVarifoldMass_eq] using hMass
  have hKBound (K : Set (SurfaceVarifoldPoint E)) (hK : IsCompact K) :
      ∃ C : ℝ≥0, ∀ j, (S j).varifold K ≤ C := by
    let A := Prod.fst '' K
    have hA : IsCompact A := hK.image continuous_fst
    obtain ⟨r,hr⟩ := hA.isBounded.subset_ball (0 : E)
    let r' := max 1 r
    have hAr : A ⊆ Metric.ball 0 r' := hr.trans (Metric.ball_subset_ball (le_max_right _ _))
    obtain ⟨f,hfA,_,hfS,hf01⟩ := exists_continuous_one_zero_of_isCompact hA
      (Metric.isOpen_ball (x := (0:E)) (ε := r')).isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hAr)
    let g (j : ℕ) := ∫ x, f x ∂surfaceVarifoldMass (S j).varifold
    have hV : Tendsto g atTop (𝓝 (∫ x, f x ∂ν)) := hMass' f f.continuous hfS
    obtain ⟨C,hC⟩ := Bornology.IsBounded.exists_norm_le (Metric.isBounded_range_of_tendsto g hV)
    let B : ℝ≥0 := Real.toNNReal (max 0 C)
    refine ⟨B,fun j ↦ ?_⟩
    let : IsFiniteMeasureOnCompacts (S j).varifold := (S j).isFiniteMeasureOnCompacts_varifold
    let : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (S j).varifold) :=
      isFiniteMeasureOnCompacts_surfaceVarifoldMass _
    have hAvol : (S j).varifold K ≤ (surfaceVarifoldMass (S j).varifold) A := by
      rw [surfaceVarifoldMass, Measure.map_apply measurable_fst hA.measurableSet]
      exact measure_mono (fun x hx ↦ mem_image_of_mem _ hx)
    have hTest := ((f.continuous.integrable_of_hasCompactSupport hfS).measure_le_integral
      (.of_forall fun x ↦ (hf01 x).1) (fun x hx ↦ (hfA hx).ge)
        : (surfaceVarifoldMass (S j).varifold) A ≤
          ENNReal.ofReal (∫ x, f x ∂surfaceVarifoldMass (S j).varifold))
    refine hAvol.trans (hTest.trans ?_)
    have hReal : (∫ x, f x ∂surfaceVarifoldMass (S j).varifold) ≤ max 0 C :=
      (le_abs_self _).trans ((by
        simpa only [Real.norm_eq_abs] using hC (g j) (mem_range_self j) :
        |∫ x, f x ∂surfaceVarifoldMass (S j).varifold| ≤ C).trans (le_max_right _ _))
    exact ENNReal.ofReal_le_ofReal hReal
  obtain ⟨W,φ,hφ,hW,hV⟩ :=
    exists_vague_subseq_of_uniform_compact_mass (fun j ↦ (S j).varifold) hKBound
  have hφ' : Tendsto φ atTop atTop := hφ.tendsto_atTop
  let : W.Regular := hW
  let : ν.Regular := hν
  let : IsFiniteMeasureOnCompacts (surfaceVarifoldMass W) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let : (surfaceVarifoldMass W).Regular := inferInstance
  refine ⟨W,φ,hφ,hW,hV,hV.surfaceVarifoldMass.unique (hMass'.comp hφ'),?_⟩
  exact isWeakStaticSurfaceShrinker_of_vague_materialDefect
    (fun j ↦ S (φ j)) (τ ∘ φ) hV (hτ.comp hφ') (fun R hR ↦ (hDefect R hR).comp hφ')

end LeanGeometry.Ilmanen1995
