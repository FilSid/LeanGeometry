module

public import LeanGeometry.GMT.QValued.DLSHarmonicSheet

/-! # The harmonic barycenter in arbitrary dimension

DLS Lemma 3.23. For a Sobolev class we assert existence of a harmonic
representative rather than pointwise regularity of every representative.
The harmonic translation must have finite Sobolev norm for the global
Dirichlet problem.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Bornology Set TauCeti InnerProductSpace
attribute [local instance] matchingMetric
variable {m n Q : ℕ} {Ω : Opens (Source (m+1))}
  {f : Source (m+1) → Sym (Source n) Q}
local notation "X" => Source (m+1)
local notation "𝓥" => volume.restrict (Ω : Set X)

/-- Euclidean vector-valued W¹,² membership in scalar coordinates. -/
@[expose] def DLSH1 (Ω : Opens (Source (m+1))) (v : Source (m+1) → Source n) : Prop :=
  ∀ i, ∃ u : W1p volume Ω 2, (W1p.valueL u : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] fun x => v x i

theorem DLSH1.add {u v : X → Source n} (hu : DLSH1 Ω u) (hv : DLSH1 Ω v) :
    DLSH1 Ω (u + v) := by
  intro i
  obtain ⟨w,hw⟩ := hu i
  obtain ⟨z,hz⟩ := hv i
  refine ⟨w + z,?_⟩
  rw [map_add]
  filter_upwards [hw,hz,Lp.coeFn_add (W1p.valueL w) (W1p.valueL z)] with x hx hy he
  rw [he,Pi.add_apply,hx,hy]
  rfl

theorem DLSH1.const_smul {u : X → Source n} (hu : DLSH1 Ω u) (c : ℝ) :
    DLSH1 Ω (c • u) := by
  intro i
  obtain ⟨w,hw⟩ := hu i
  refine ⟨c • w,?_⟩
  rw [map_smul]
  filter_upwards [hw,Lp.coeFn_smul c (W1p.valueL w)] with x hx he
  rw [he,Pi.smul_apply,hx]
  rfl

private theorem scaled_eq (f : X → Sym (Source n) Q) :
    dlsOne ∘ dlsScaledCenter ∘ f = Real.sqrt Q • (sheetBarycenter ∘ f) := by
  ext x
  simp only [Function.comp_apply,dlsOne,dlsScaledCenter,dls_singleton_value,Pi.smul_apply]

variable [NeZero Q]

/-- Splitting in unscaled coordinates. The centered factor minimizes
independently, and the center has a harmonic representative in W¹,². -/
theorem dls_dir_minimizing_iff_harmonic_center (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) :
    IsDirMinimizing Ω f ↔ IsDirMinimizing Ω (centeredSheets ∘ f) ∧
      DLSH1 Ω (sheetBarycenter ∘ f) ∧
      ∃ u : X → Source n, HarmonicOnNhd u (Ω : Set X) ∧ sheetBarycenter ∘ f =ᵐ[𝓥] u := by
  rw [dls_minimizing_iff_centered h hb]
  apply and_congr_right
  intro _
  have hp : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQ : Real.sqrt Q ≠ 0 := by positivity
  constructor
  · intro hf
    obtain ⟨w,hw⟩ := dls_one_lift_exists h hb hf.choose_spec.1.1
    have hh : DLSH1 Ω (dlsOne ∘ dlsScaledCenter ∘ f) := fun i => ⟨w i,hw i⟩
    rw [scaled_eq] at hh
    obtain ⟨v,hv,he⟩ := (hw.harmonic_iff h hb).mp hf
    rw [scaled_eq] at he
    refine ⟨?_,(Real.sqrt Q)⁻¹ • v,hv.const_smul,?_⟩
    · simpa only [inv_smul_smul₀ hQ] using hh.const_smul (Real.sqrt Q)⁻¹
    filter_upwards [he] with x hx
    rw [Pi.smul_apply,← hx,Pi.smul_apply,inv_smul_smul₀ hQ]
  rintro ⟨hh,v,hv,he⟩
  have hl := hh.const_smul (Real.sqrt Q)
  rw [← scaled_eq] at hl
  choose w hw using hl
  have hw' : DLSOneLift (dlsScaledCenter ∘ f) w := hw
  apply (hw'.harmonic_iff h hb).mpr
  refine ⟨Real.sqrt Q • v,hv.const_smul,?_⟩
  rw [scaled_eq]
  filter_upwards [he] with x hx
  rw [Pi.smul_apply,Pi.smul_apply,hx]

/-- Lemma 3.23(a), with the representative made explicit. -/
theorem dls_lemma_3_23_a (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    (hf : IsDirMinimizing Ω f) :
    ∃ u : X → Source n, HarmonicOnNhd u (Ω : Set X) ∧ sheetBarycenter ∘ f =ᵐ[𝓥] u :=
  ((dls_dir_minimizing_iff_harmonic_center h hb).mp hf).2.2

/-- Lemma 3.23(b) for a harmonic translation in the global Sobolev class. -/
theorem dls_lemma_3_23_b (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    (hf : IsDirMinimizing Ω f) {ζ : X → Source n} (hz : HarmonicOnNhd ζ (Ω : Set X))
    (hζ : DLSH1 Ω ζ) :
    IsDirMinimizing Ω (fun x => (f x).map (· + ζ x)) := by
  obtain ⟨hc,hs,u,hu,he⟩ := (dls_dir_minimizing_iff_harmonic_center h hb).mp hf
  apply (dls_dir_minimizing_iff_harmonic_center h hb).mpr
  have h1 : centeredSheets ∘ (fun x => (f x).map (· + ζ x)) = centeredSheets ∘ f :=
    funext fun x => centeredSheets_add _ _
  have h2 : sheetBarycenter ∘ (fun x => (f x).map (· + ζ x)) = sheetBarycenter ∘ f + ζ :=
    funext fun x => sheetBarycenter_add _ _
  rw [h1,h2]
  exact ⟨hc,hs.add hζ,u + ζ,hu.add hz,he.add EventuallyEq.rfl⟩

end LeanGeometry.QValued
