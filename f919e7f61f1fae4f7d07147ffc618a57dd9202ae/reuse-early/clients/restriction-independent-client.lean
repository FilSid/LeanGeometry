module
public import LeanGeometry.GMT.Varifold.Basic

open MeasureTheory LeanGeometry.GMT.Varifold
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {m : ℕ} (V : Measure (E × OpenGA.Grassmannian E m)) {U A : Set E}

example : weight V = V.map Prod.fst := rfl

example : IsOn U V ↔ IsOpen U ∧ V.map Prod.fst Uᶜ = 0 ∧
    ∀ K : Set E, IsCompact K → K ⊆ U → (V.map Prod.fst) K < ⊤ := Iff.rfl

example (hA : MeasurableSet A) :
    weight V A = V (A ×ˢ (Set.univ : Set (OpenGA.Grassmannian E m))) := by
  rw [weight_apply V hA]
  congr 1
  ext p
  simp

example (hU : MeasurableSet U) :
    weight (V.restrict (Prod.fst ⁻¹' U)) = (weight V).restrict U :=
  (Measure.restrict_map (μ := V) measurable_fst hU).symm

example (hA : MeasurableSet A) :
    weight (V.restrict (Prod.fst ⁻¹' U)) A = V (Prod.fst ⁻¹' (A ∩ U)) := by
  rw [weight_apply (V.restrict _) hA, Measure.restrict_apply (measurable_fst hA)]
  rfl

example [BorelSpace E] (h : IsOn U V) (K : Set E) (hc : IsCompact K) (hs : K ⊆ U) :
    V (Prod.fst ⁻¹' Uᶜ) = 0 ∧ V (Prod.fst ⁻¹' K) < ⊤ := by
  rw [← weight_apply V h.1.measurableSet.compl, ← weight_apply V hc.isClosed.measurableSet]
  exact ⟨h.2.1, h.2.2 K hc hs⟩

example (W : Measure (ℝ × OpenGA.Grassmannian ℝ 1)) :
    weight (W.restrict (Prod.fst ⁻¹' ({0} : Set ℝ))) = (weight W).restrict {0} :=
  (Measure.restrict_map (μ := W) measurable_fst (measurableSet_singleton 0)).symm

example {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (f : α → β) (hf : Measurable f) (s : Set β) (hs : MeasurableSet s) :
    (μ.map f).restrict s = (μ.restrict (f ⁻¹' s)).map f :=
  Measure.restrict_map hf hs

example [BorelSpace E] (x : E) (P Q : OpenGA.Grassmannian E m) :
    weight ((Measure.dirac (x, P) + Measure.dirac (x, Q)).restrict
      (Prod.fst ⁻¹' ({x} : Set E))) {x} = 1 + 1 := by
  rw [weight_apply _ (measurableSet_singleton _),
    Measure.restrict_apply (measurable_fst (measurableSet_singleton _)), Set.inter_self,
    add_apply, Measure.dirac_apply' _ (measurable_fst (measurableSet_singleton _)),
    Measure.dirac_apply' _ (measurable_fst (measurableSet_singleton _))]
  simp

open Lean in
run_cmd do
  let env := (← getEnv).setExporting true
  for n in [`LeanGeometry.GMT.Varifold.weight, `LeanGeometry.GMT.Varifold.IsOn,
            `LeanGeometry.GMT.Varifold.weight_apply, `MeasureTheory.Measure.restrict_map] do
    unless (env.find? n).isSome do throwError "Not exported"
    let some i := env.getModuleIdxFor? n | throwError "Owner missing"
    IO.println s!"Provider {n} {env.header.moduleNames[i.toNat]!}"

#print weight
#print IsOn
#print sig weight_apply
#print sig Measure.restrict_map
#print axioms weight
#print axioms IsOn
#print axioms weight_apply
#print axioms Measure.restrict_map
