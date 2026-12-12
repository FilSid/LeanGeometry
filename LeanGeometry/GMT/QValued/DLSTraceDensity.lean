module

public import LeanGeometry.GMT.QValued.DLSTraceChartGeometry
import LeanGeometry.GMT.QValued.DLSEmbedExtension
import TauCeti.Analysis.Sobolev.W1p.Density

/-! # Extension and density for scalar Sobolev functions

On the bounded domains of the Dirichlet problem in De Lellis–Spadaro,
Theorem 0.8, flattening and reflection give a local extension near each
boundary point. Smooth cutoffs glue these extensions on the compact
closure. Whole-space density then gives approximation in the Sobolev
norm by functions with continuous representatives on the closure.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter TauCeti Set Metric
open scoped ENNReal ContDiff Topology Distributions

variable {n : ℕ} {Ω : Opens (Source (n+1))}

local notation "X" => Source (n+1)

/-- Every scalar Sobolev function on a bounded domain with boundary
charts is the restriction of a whole-space Sobolev function. -/
theorem dls_w1p_extension (hb : Bornology.IsBounded (Ω : Set X)) (h : HasDLSBoundaryCharts Ω)
    (w : W1p volume Ω 2) :
    ∃ u : W1p volume (⊤ : Opens X) 2, W1p.restrictL (le_top : Ω ≤ ⊤) u = w :=
  dls_w1p_extension_all hb h w

/-- Functions represented by globally continuous functions are dense
for the full Sobolev norm, including the weak gradient component. -/
theorem dls_dense_continuous_w1p_all {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hb : Bornology.IsBounded (Ω : Set X))
    (h : HasDLSBoundaryCharts Ω) :
    Dense {w : W1p volume Ω p | ∃ f : X → ℝ, Continuous f ∧
      (W1p.valueL w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] f} := by
  intro w
  obtain ⟨u,rfl⟩ := dls_w1p_extension_all hb h w
  let R : W1p volume (⊤ : Opens X) p →L[ℝ] W1p volume Ω p := W1p.restrictL le_top
  have hd := W1p.denseRange_ofTestFunctionₗ_top hp u
  refine closure_mono ?_ (image_closure_subset_closure_image R.continuous
    (mem_image_of_mem R hd))
  rintro _ ⟨_,⟨φ,rfl⟩,rfl⟩
  refine ⟨φ,φ.contDiff.continuous,?_⟩
  rw [W1p.valueL_apply]
  refine (W1p.value_restrictL_ae le_top _).trans ?_
  rw [W1p.value_ofTestFunctionₗ]
  have hφ := testFunctionLp_apply_ae (mu := volume) p φ
  simp only [Opens.coe_top,Measure.restrict_univ] at hφ
  exact ae_restrict_of_ae hφ

/-- Functions represented by globally continuous functions are dense
for the full Sobolev norm, including the weak gradient component. -/
theorem dls_dense_continuous_w1p (hb : Bornology.IsBounded (Ω : Set X))
    (h : HasDLSBoundaryCharts Ω) :
    Dense {w : W1p volume Ω 2 | ∃ f : X → ℝ, Continuous f ∧
      (W1p.valueL w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] f} :=
  dls_dense_continuous_w1p_all (p := 2) (by simp) hb h

end LeanGeometry.QValued
