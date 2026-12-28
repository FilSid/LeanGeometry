module

public import LeanGeometry.Bridges.Kahler.MixedStokes
import LeanGeometry.Geometry.Kahler.Pluriharmonic
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Conservation of mixed masses on compact fibers

An exact complex Hessian integrates to zero against any semidefinite
closed factors on a compact complex manifold. Replacing one slot at a
time gives the mass of every mixed product of rescaled representatives
of a fixed Kähler class.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix MeasureTheory Filter Equiv Function Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private theorem exact_slot_zero (hw : IsPositiveForm w) (A : Fin n → ↥(closedForms n X))
    (hA : ∀ i (e : Chart n X) z, z ∈ e.val.target → (metricMatrix (A i) e z).PosSemidef)
    (i : Fin n) (p : FunR) :
    (∫ x, mixedDensity w (update A i (ddC n X p)) x ∂μ(w,hw)) = 0 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    let σ : Perm (Fin (n + 1)) := swap 0 i
    let B := fun j : Fin n ↦ A (σ j.succ)
    let t : C^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), X; ℝ⟯ := ContMDiffMap.const 1
    have ht : ddC (n+1) X t = 0 :=
      ddC_zero_of_locally_constant t (fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
    have hi := hw.integral_mixedDensity_ddC_comm B (fun _ ↦ hA _) t p
      (HasCompactSupport.of_compactSpace _)
    rw [ht,(mixedDensity w).map_coord_zero 0 (Fin.cons_zero _ _)] at hi
    have he : update A i (ddC _ X p) ∘ σ = Fin.cons (ddC _ X p) B := by
      funext j
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp [σ]
      have hn : σ k.succ ≠ i := by
        have h0 : σ 0 = i := swap_apply_left _ _
        exact fun h ↦ k.succ_ne_zero (σ.injective (h.trans h0.symm))
      simp [update_of_ne hn,B]
    rw [← mixedDensity_perm _ _ σ,he]
    simpa only [show ∀ x, t x = 1 from fun _ ↦ rfl,one_mul,Pi.zero_apply,mul_zero,
      integral_zero] using hi

/-- The mass of a mixed product on a compact manifold is its background
mass times the product of the scales. All factors may vary independently. -/
theorem integral_mixedDensity_of_exact (hw : IsPositiveForm w) (A : Fin n → ↥(closedForms n X))
    (hA : ∀ i (e : Chart n X) z, z ∈ e.val.target → (metricMatrix (A i) e z).PosSemidef)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (p : Fin n → FunR) (he : ∀ i, A i = c i • w + ddC n X (p i)) :
    (∫ x, mixedDensity w A x ∂μ(w,hw)) = (∏ i, c i) * μ(w,hw).real univ := by
  have : IsFiniteMeasureOnCompacts μ(w,hw) := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hi (B : Fin n → ↥(closedForms n X)) : Integrable (mixedDensity w B) μ(w,hw) :=
    (hw.mixedDensity_continuous B).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let B := fun (s : Finset (Fin n)) (j : Fin n) ↦ if j ∈ s then A j else c j • w
  have hB (s : Finset (Fin n)) (j : Fin n) (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
      (metricMatrix (B s j) e z).PosSemidef := by
    unfold B
    split
    · exact hA j e z hz
    rw [metricMatrix_smul]
    exact (hw.posDef e hz).posSemidef.smul (hc j)
  have hmass (s : Finset (Fin n)) :
      (∫ x, mixedDensity w (B s) x ∂μ(w,hw)) = (∏ i, c i) * μ(w,hw).real univ := by
    induction s using Finset.induction_on with
    | empty =>
      have he₀ : B ∅ = (fun i ↦ c i • w) := by funext i; simp [B]
      rw [he₀,(mixedDensity w).map_smul_univ c (fun _ ↦ w)]
      simp only [Pi.smul_apply,smul_eq_mul,hw.mixedDensity_self,mul_one,integral_const,
        RingHom.id_apply,mul_comm]
    | @insert i s his ih =>
      have h₁ : B (insert i s) = update (B s) i (A i) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [B]
        simp [B,hj]
      have h₂ : update (B s) i (c i • w) = B s := by
        rw [← show B s i = c i • w by simp [B,his],update_eq_self]
      rw [h₁, he, MultilinearMap.map_update_add, h₂]
      simp only [Pi.add_apply]
      rw [integral_add (hi _) (hi _),hw.exact_slot_zero (B s) (hB s),add_zero,ih]
  have hu : B Finset.univ = A := by funext i; simp [B]
  exact hu ▸ hmass Finset.univ

end LeanGeometry.Kahler.IsPositiveForm
