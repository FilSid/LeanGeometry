import LeanGeometry.KahlerRicciFlow.CalabiYau
import LeanGeometry.KahlerRicciFlow.PotentialAndVolume
import Lean.Util.FoldConsts
import Mathlib.Util.AssertNoSorry

#check KAWA.IsKahlerRicciFlowOn.bounded_topPower_iff_deRham_firstChern_zero

example :
    open KAWA in
    open scoped Manifold ContDiff in
    ∀ (n : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
      [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
      (w₀ : ↥(closedForms n X)) (w : ℝ → ↥(closedForms n X)),
      IsKahlerRicciFlowOn w₀ w ⊤ → ∀ h₀ : IsKahler w₀,
      h11ToDeRham n X (firstChernClass w₀ h₀) ≠ 0 →
      ∀ C : ℝ, 0 < C → ∃ t : ℝ, 0 ≤ t ∧ C < topPowerIntegral h₀ (w t) := by
  intro n X _ _ _ _ _ w₀ w hw h₀ hc C hC
  by_contra! h
  exact hc ((hw.bounded_topPower_iff_deRham_firstChern_zero h₀).mp ⟨C, hC, h⟩)

section
open KAWA
open scoped Manifold ContDiff ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}

-- Start with an ordinary primitive. Evaluate the *same* potential at
-- any chosen point only after invoking the connected uniqueness result.
example [ConnectedSpace X] (h₀ : IsKahler w₀) (a : ↥(closedForms n X))
    (β : ↥(smoothOneForms n X))
    (hβ : ∀ e z, z ∈ e.val.target → a.val e z = extDeriv (β.val e) z) :
    ∃ f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯, ddC n X f = a ∧
      ∀ g : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯, ddC n X g = a →
        ∀ x : X, g x = f x → ∀ y : X, g y = f y := by
  obtain ⟨f, hf, hu⟩ := ddbar_lemma h₀ (a := a) ⟨β, hβ⟩
  refine ⟨f, hf, ?_⟩
  intro g hg x hx y
  obtain ⟨c, hc⟩ := hu g hg
  have h : c = 0 := add_left_cancel ((hc x).symm.trans (hx.trans (add_zero _).symm))
  rw [hc, h, add_zero]

-- Compare arbitrary representatives. There is no connectedness restriction.
example (h₀ : IsKahler w₀) (a b : ↥(closedForms n X)) :
    deRhamClass n X (forgetFormType n X a) = deRhamClass n X (forgetFormType n X b) ↔
      ∃ f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯, a = b + ddC n X f := by
  rw [← h11ToDeRham_apply, ← h11ToDeRham_apply, (h11ToDeRham_injective h₀).eq_iff,
    class_eq_iff]

example (z : deRhamH2 n X) :
    z ∈ (h11ToDeRham n X).range ↔
      ∃ a : ↥(closedForms n X), deRhamClass n X (forgetFormType n X a) = z := by
  constructor
  · rintro ⟨⟨a⟩, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨classOf n X a, rfl⟩

-- The auxiliary metric need not be the initial metric.
example (hw : IsKahlerRicciFlowOn w₀ w ⊤) (h₀ : IsKahler w₀) {b : ↥(closedForms n X)}
    (hb : IsKahler b) {t : ℝ} (ht : 0 ≤ t) :
    classOf n X (w t) = classOf n X w₀ - t • classOf n X (ricciVolume (kahlerVolume b hb)) := by
  rw [hw.class_eq h₀ ht ENNReal.ofReal_lt_top, ricciVolume_class hb,
    firstChernClass_eq h₀ hb, smul_smul, mul_comm t]

-- Use a single bound on the top power to control the metric at every time.
example (hw : IsKahlerRicciFlowOn w₀ w ⊤) (h₀ : IsKahler w₀) {C : ℝ}
    (hC : 0 < C) (hb : ∀ t : ℝ, 0 ≤ t → topPowerIntegral h₀ (w t) ≤ C) :
    (∀ (t : ℝ) (ht : 0 ≤ t), kahlerMetricVolume
      (hw.kahler_at_time ht ENNReal.ofReal_lt_top) = kahlerMetricVolume h₀) ∧
    ∀ (hn : 0 < n) (a : ↥(closedForms n X)), classOf n X a = -firstChernClass w₀ h₀ →
      firstMixedIntegral hn h₀ a = 0 := by
  have bound := (hw.bounded_topPower_iff_bounded_volume h₀).mp ⟨C, hC, hb⟩
  have hc := (hw.bounded_volume_iff_firstChern_zero h₀).mp bound
  obtain ⟨_, _, hv⟩ := bound
  exact ⟨fun _ ht ↦ hw.volume_constant_of_firstChern_zero h₀ hc ht ENNReal.ofReal_lt_top,
    fun hn _ ha ↦ hw.firstMixed_zero_of_bounded_volume hn h₀ ha hv⟩

assert_no_sorry KAWA.ddbar_lemma
assert_no_sorry KAWA.h11ToDeRham_injective
assert_no_sorry KAWA.IsKahlerRicciFlowOn.class_eq
assert_no_sorry KAWA.ricciVolume_class
assert_no_sorry KAWA.firstChernClass_eq
assert_no_sorry KAWA.IsKahlerRicciFlowOn.bounded_topPower_iff_deRham_firstChern_zero
assert_no_sorry KAWA.IsKahlerRicciFlowOn.volume_constant_of_firstChern_zero
assert_no_sorry KAWA.IsKahlerRicciFlowOn.firstMixed_zero_of_bounded_volume
end

-- The subject collection explicitly reexports every integration module.
-- Inspect private constants as well as exports, including proof dependencies.
-- Routine CI checks the applications above and runs the deployed whole-library
-- audit. Only the full path needs this additional migration table.
open Lean Elab Command
run_cmd do
  if (← IO.getEnv "PAPER_RETIREMENT") == some "false" then return
  let env ← getEnv
  let entry := `LeanGeometry.KahlerRicciFlow.PotentialAndVolume
  let some idx := env.getModuleIdx? entry | throwError "Missing {entry}"
  let some root := env.header.moduleData[idx.toNat]? | throwError "Missing data for {entry}"
  let mut targets : NameSet := {entry}
  for imp in root.imports do
    if imp.isExported && (`LeanGeometry).isPrefixOf imp.module then
      targets := targets.insert imp.module
  let mut names : NameSet := {}
  for modName in targets do
    let some i := env.getModuleIdx? modName | throwError "Missing {modName}"
    let some mod := env.header.moduleData[i.toNat]? | throwError "Missing data for {modName}"
    logInfo m!"MODULE {modName} {mod.constNames.size}"
    for name in mod.constNames do
      names := names.insert name
      let ax ← liftCoreM (Lean.collectAxioms name)
      for a in ax do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
          throwError "Forbidden axiom {a} at {name}"
      logInfo m!"AX {modName} {name} {ax}"
      let id := mkIdent name
      do
        elabCommand (← `(assert_no_sorry $id:ident))
      elabCommand (← `(#print axioms $id:ident))
  if names.isEmpty then throwError "No Kähler integration declarations"
  for name in names do
    let some ci := env.find? name | throwError "Declaration is absent: {name}"
    for dep in ci.getUsedConstantsAsSet do
      -- The former bridge also calls private lecture proofs. Their full
      -- names do not start with KAWA. Resolve their actual module instead.
      let localOwner := (env.getModuleIdxFor? dep).any fun i ↦
        (`LeanGeometry).isPrefixOf env.header.moduleNames[i.toNat]!
      if names.contains dep || (`KAWA).isPrefixOf dep || localOwner then
        logInfo m!"EDGE {name} {dep}"
