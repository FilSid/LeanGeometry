module

public import LeanGeometry.GMT.QValued.DLSHarmonicAnalyticSeries
public import LeanGeometry.GMT.QValued.DLSRegularity
import Mathlib.Analysis.Analytic.Constructions
import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic

/-! # Analyticity of harmonic sheets and the collapsed regular case -/

public section
noncomputable section
namespace LeanGeometry.QValued
open InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

variable {m n : ℕ} {U : Set (Source m)} {f : Source m → ℝ}
  {x y : Source m} {s r M : ℝ}
local notation "X" => Source m


variable {Q : ℕ} {ζ : Source m → Source n}

/-- Real analyticity of a vector-valued harmonic map. -/
theorem dls_harmonic_analytic (h : HarmonicOnNhd ζ U) : AnalyticOnNhd ℝ ζ U := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let l (i : Fin n) := (EuclideanSpace.proj (𝕜:=ℝ) i : Source n →L[ℝ] ℝ)
  let g (i : Fin n) : X → Source n := (l i ∘ ζ) • (fun _ => e i)
  have he : ζ = ∑ i, g i := by
    funext y
    rw [Finset.sum_apply]
    exact (e.sum_repr (ζ y)).symm
  intro x hx
  rw [he]
  exact Finset.analyticAt_sum _ fun i _ =>
    (dls_harmonic_analyticAt ((h x hx).comp_CLM (l i))).smul analyticAt_const

/-- A harmonic sheet with constant multiplicity is regular everywhere. -/
theorem dls_singularSet_replicate_eq_empty {f : X → Sym (Source n) Q}
    (ho : IsOpen U) (h : HarmonicOnNhd ζ U)
    (he : ∀ y ∈ U, f y = Sym.replicate Q (ζ y)) : dlsSingularSet U f = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro x ⟨hx,hn⟩
  apply hn
  refine ⟨U,ho,hx,Subset.rfl,fun _ => ζ,fun _ => dls_harmonic_analytic h,?_,
    fun _ _ => .inl (fun _ _ => rfl)⟩
  filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
  rw [he y hy,List.ofFn_const,Multiset.coe_replicate,Sym.val_replicate]

end LeanGeometry.QValued
