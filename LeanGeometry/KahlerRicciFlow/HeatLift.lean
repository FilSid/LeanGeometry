module

public import LeanGeometry.KahlerRicciFlow.DomainRealization

/-! # Bounded complex Hessian operators from the real coordinate entries -/

public section
namespace KAWA
open Set Filter LeanGeometry Matrix
open scoped Topology Manifold ContDiff BoundedContinuousFunction ENNReal Matrix.Norms.Elementwise
noncomputable section

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1500000

local notation "J" => Icc (0 : ℝ) 1
local notation "clip" => (projIcc (0 : ℝ) 1 zero_le_one)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {α : ℝ}
local notation "G" => (chartForcing s e K α)
local notation "P" => ChartPoints s K
local notation "H" => (chartPieces s K α)
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "D" => (potentialDomain s e K U α)
local notation "Q" => JetPoints s U

private def complexPair (p : P) : (↥H × ↥H) →L[ℝ] ℂ where
  toFun := fun y ↦ ⟨y.1.val.1 p, y.2.val.1 p⟩
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun r u ↦ by
    apply Complex.ext
    · rw [Complex.smul_re,RingHom.id_apply]
      rfl
    · rw [Complex.smul_im,RingHom.id_apply]
      rfl
  cont := by
    have h : Continuous (fun u : H ↦ u.val.1 p) :=
      (lp.lipschitzWith_one_eval ∞ p).continuous.comp continuous_subtype_val.fst
    have he (a b : ℝ) : (⟨a,b⟩ : ℂ) = (a : ℂ) + (b : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    simp_rw [he]
    exact (Complex.continuous_ofReal.comp (h.comp continuous_fst)).add
      ((Complex.continuous_ofReal.comp (h.comp continuous_snd)).mul continuous_const)

/-- A bounded linear matrix-valued realization, with both real components
of each complex entry bounded in the chart Hölder norm. -/
@[expose] def HasLeviLift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset X) (K : X → Set (Fin n → ℂ)) (α : ℝ) (a : ChartPoints s K → E → M) : Prop :=
  ∃ B : ChartPoints s K → E →L[ℝ] M, (∀ p u, B p u = a p u) ∧
    ∀ i j, ∃ L R : E →L[ℝ] ↥(chartPieces s K α), ∀ u p,
      (L u).val.1 p = (B p u i j).re ∧ (R u).val.1 p = (B p u i j).im

omit [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] in
private theorem assemble {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Fin n → Fin n → E →L[ℝ] ↥H × ↥H) (a : P → E → M)
    (ha : ∀ p u, (Matrix.of fun i j ↦ complexPair (α := α) p (R i j u)) = a p u) :
    HasLeviLift s K α a := by
  let B (p : P) : E →L[ℝ] M :=
    { toFun := fun u ↦ Matrix.of fun i j ↦ complexPair (α := α) p (R i j u)
      map_add' := fun u v ↦ by
        ext i j
        simp only [of_apply,map_add,Matrix.add_apply]
      map_smul' := fun r u ↦ by
        ext i j
        simp only [of_apply,map_smul,Matrix.smul_apply,RingHom.id_apply]
      cont := continuous_matrix fun i j ↦ (complexPair (α := α) p).continuous.comp
        (R i j).continuous }
  exact ⟨B,ha,fun i j ↦ ⟨(ContinuousLinearMap.fst ℝ _ _).comp (R i j),
    (ContinuousLinearMap.snd ℝ _ _).comp (R i j),fun _ _ ↦ ⟨rfl,rfl⟩⟩⟩

omit [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] in
private theorem of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : P → E → M) (r : Fin n → Fin n → E → ↥H × ↥H)
    (ha : ∀ p u i j, (r i j u).1.val.1 p = (a p u i j).re ∧
      (r i j u).2.val.1 p = (a p u i j).im)
    (R : Fin n → Fin n → E →L[ℝ] ↥H × ↥H) (hr : ∀ i j u, R i j u = r i j u) :
    HasLeviLift s K α a := by
  apply assemble R
  intro p u
  ext i j
  simp only [of_apply,hr]
  exact Complex.ext (ha p u i j).1 (ha p u i j).2

/-- The complex Levi Hessian on the zero-initial graph has a bounded
linear lift on every coordinate piece. -/
theorem exists_potentialLevi (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i) :
    HasLeviLift (E := ↥D) s K α
      (fun p u ↦ chartLevi (fun x ↦ potentialValue u (x,p.2.val.1)) (e p.1) p.2.val.2) :=
  of_entries (s := s) (K := K) (α := α) (E := ↥D)
    (fun p u ↦ chartLevi (fun x ↦ potentialValue u (x,p.2.val.1)) (e p.1) p.2.val.2)
    (fun i j u ↦ u.val.2.2.2.2 i j) (potentialEntry_spec ho hk)
    (potentialEntry (s := s) (e := e) (K := K) (U := U) (α := α)) (fun _ _ _ ↦ rfl)

end
end KAWA
