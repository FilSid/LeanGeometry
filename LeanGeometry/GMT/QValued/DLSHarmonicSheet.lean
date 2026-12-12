module

public import LeanGeometry.GMT.QValued.DLSOneVariation
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement
import TauCeti.Analysis.PDE.ClassicalSolution

/-! # Weyl's lemma and the single-sheet Dirichlet principle

DLS Lemma 3.23. The variational equation yields an actual harmonic
representative. Green's identity gives the reverse implication.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Bornology Set TauCeti TauCeti.PDE
open InnerProductSpace Laplacian
open scoped InnerProductSpace
attribute [local instance] matchingMetric
variable {m n : ℕ} {Ω : Opens (Source (m+1))}
    {f : Source (m+1) → Sym (Source n) 1} {w : Fin n → W1p volume Ω 2}
local notation "X" => Source (m+1)
local notation "𝓥" => volume.restrict (Ω : Set X)

/-- Harmonicity of a Sobolev class is equivalent to admitting a classical
harmonic representative. No boundary hypothesis enters this step. -/
theorem dls_harmonic_jet_iff (u : W1p volume Ω 2) :
    DLSHarmonicJet u ↔ ∃ g : X → ℝ, HarmonicOnNhd g (Ω : Set X) ∧
      (W1p.valueL u : X → ℝ) =ᵐ[𝓥] g := by
  rw [W1p.valueL_apply]
  constructor
  · intro hu
    apply exists_harmonicOnNhd_ae_eq_of_forall_energyFormH1_eq_zero
    intro φ
    rw [energyFormH1_one_zero_zero_eq_inner]
    exact hu _ (W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)
  rintro ⟨g,hg,he⟩ v hv
  have hz : Δ g =ᵐ[𝓥] 0 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact (hg x hx).2.self_of_nhds
  have hd : MemLp (Δ g) 2 𝓥 := (MemLp.zero).ae_eq hz.symm
  have h := energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
    hg.contDiffOn he hd ⟨v,hv⟩
  rw [← energyFormH1_one_zero_zero_eq_inner,h]
  apply integral_eq_zero_of_ae
  filter_upwards [hz] with x hx
  simp [hx]

/-- DLS in multiplicity one, for all positive source dimensions. -/
theorem DLSOneLift.harmonic_iff (hw : DLSOneLift f w)
    (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X)) :
    IsDirMinimizing Ω f ↔ ∃ g : X → Source n, HarmonicOnNhd g (Ω : Set X) ∧
      dlsOne ∘ f =ᵐ[𝓥] g := by
  rw [hw.minimizing_iff h hb]
  constructor
  · intro hh
    choose v hv he using fun i => (dls_harmonic_jet_iff _).mp (hh i)
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    let l (i : Fin n) := (ContinuousLinearMap.id ℝ ℝ).smulRight (e i)
    refine ⟨_,HarmonicOnNhd.sum (f := fun i => (l i) ∘ (v i))
      (u := Finset.univ) (fun i _ => (hv i).comp_CLM (l i)),?_⟩
    filter_upwards [ae_all_iff.mpr fun i => (hw i).symm.trans (he i)] with x hx
    have hs : ∑ i, dlsOne (f x) i • e i = dlsOne (f x) := e.sum_repr _
    simp only [Function.comp_apply,l,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply,← hx,hs]
  rintro ⟨g,hg,he⟩ i
  apply (dls_harmonic_jet_iff _).mpr
  let l : Source n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) i
  exact ⟨_,hg.comp_CLM l,(hw i).trans (he.fun_comp l)⟩

end LeanGeometry.QValued
