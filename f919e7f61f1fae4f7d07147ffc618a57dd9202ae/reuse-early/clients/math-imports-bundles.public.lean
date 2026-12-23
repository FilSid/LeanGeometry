module
public import LeanGeometry.Imports.Bundles

set_option warningAsError true
open scoped Manifold ContDiff
open Bundle

#check @CovariantDerivative.trivial
#check @CovariantDerivative.trivial_apply
#check @CovariantDerivative.trivial_contMDiff
#print axioms CovariantDerivative.trivial
#print axioms CovariantDerivative.trivial_apply
#print axioms CovariantDerivative.trivial_contMDiff

run_cmd do
  let env := (← Lean.getEnv).setExporting true
  let upstream := `TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
  for (decl, owner) in [(``CovariantDerivative.trivial, upstream),
      (``CovariantDerivative.trivial_apply, upstream),
      (``CovariantDerivative.trivial_contMDiff, `LeanGeometry.Imports.Bundles)] do
    unless (env.find? decl).isSome do throwError "not public {decl}"
    let some idx := env.getModuleIdxFor? decl | throwError "provider missing for {decl}"
    let actual := env.header.moduleNames[idx.toNat]!
    unless actual == owner do throwError "unexpected provider {actual} for {decl}"
    Lean.logInfo m!"{decl} from {actual}"

noncomputable section General
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]

example : CovariantDerivative I F (Bundle.Trivial M F) :=
  CovariantDerivative.trivial F

example (σ : M → F) (x : M) :
    CovariantDerivative.trivial (I := I) F σ x = mvfderiv I σ x :=
  CovariantDerivative.trivial_apply (I := I) F σ x

example (σ : M → F) (x : M) (v : TangentSpace I x) :
    CovariantDerivative.trivial (I := I) F σ x v =
      NormedSpace.fromTangentSpace (σ x) (mfderiv I 𝓘(𝕜, F) σ x v) := by
  rw [CovariantDerivative.trivial_apply]
  rfl

example (σ : M → F) (x : M) (h : ¬ MDifferentiableAt I 𝓘(𝕜, F) σ x) :
    CovariantDerivative.trivial (I := I) F σ x = 0 := by
  rw [CovariantDerivative.trivial_apply, mvfderiv, mfderiv_zero_of_not_mdifferentiableAt h]
  exact ContinuousLinearMap.comp_zero _

example (x : F) (v : TangentSpace 𝓘(𝕜, F) x) :
    CovariantDerivative.trivial (I := 𝓘(𝕜, F)) F id x v =
      NormedSpace.fromTangentSpace x v := by
  rw [CovariantDerivative.trivial_apply, mvfderiv, mfderiv_id]
  rfl

variable [IsManifold I 1 M] (n : ℕ∞ω)

#synth CovariantDerivative.ContMDiffCovariantDerivative (CovariantDerivative.trivial (I := I) (M := M) F) n

example : CovariantDerivative.ContMDiffCovariantDerivative (CovariantDerivative.trivial (I := I) (M := M) F) n :=
  CovariantDerivative.trivial_contMDiff I M F n

example (σ : ∀ x, Bundle.Trivial M F x) (hσ : CMDiff (n + 1) (T% σ)) :
    ContMDiff I (I.prod 𝓘(𝕜, E →L[𝕜] F)) n
      (fun x ↦ (⟨x, CovariantDerivative.trivial (I := I) F σ x⟩ :
        TotalSpace (E →L[𝕜] F) fun x ↦ TangentSpace I x →L[𝕜] Bundle.Trivial M F x)) := by
  have hc : CovariantDerivative.ContMDiffCovariantDerivative (CovariantDerivative.trivial (I := I) (M := M) F) n :=
    inferInstance
  exact contMDiffOn_univ.mp (hc.contMDiff.contMDiff (σ := σ) (contMDiffOn_univ.mpr hσ))
end General

#synth CovariantDerivative.ContMDiffCovariantDerivative
  (CovariantDerivative.trivial (I := 𝓘(ℝ, ℝ)) (M := ℝ) ℝ) ∞
