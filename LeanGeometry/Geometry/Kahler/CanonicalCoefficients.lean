module

public import LeanGeometry.Geometry.Kahler.CanonicalFrame

/-! # Equivariant anticanonical coefficients on the regular locus

An ambient family of sections is expressed in linear chart frames.
The frame change and the action of the flow on a fibre are geometric
inputs independent of the choice of section. Restricting a weight
component nonzero at the vertex gives the required transformation
laws for a single nowhere vanishing holomorphic coefficient family.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Topology
open scoped ContDiff

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)

/-- Data of a finite weight decomposition of a section generating the
m-th anticanonical power at the vertex. The transformation laws are
imposed on the linear frames, only on the charts where they are used.
The ambient fibres include the fibre at a possibly singular vertex. -/
structure AnticanonicalFamily (m : ℕ) (j : X → Y) (Φ : Flow ℝ X) (Ψ : Flow ℝ Y) (o : Y)
    (E : Y → Type*) [∀ y, AddCommMonoid (E y)] [∀ y, Module ℂ (E y)]
    {I : Type*} [Fintype I] (r : I → ℝ) where
  σ : I → ∀ y, E y
  L : ∀ t y, E y →ₗ[ℂ] E (Ψ t y)
  T : Chart n X → ∀ y, E y →ₗ[ℂ] ℂ
  generates : ∑ i, σ i o ≠ 0
  closed : ∀ i, IsClosed {y | σ i y = 0}
  covariance : ∀ i t y, σ i (Ψ t y) = (Real.exp (r i * t) : ℂ) • L t y (σ i y)
  injective : ∀ (e : Chart n X) x, x ∈ e.val.source → Function.Injective (T e (j x))
  holomorphic : ∀ i (e : Chart n X) z, z ∈ e.val.target →
    ContDiffAt ℂ ω (fun w ↦ T e (j (e.val.symm w)) (σ i (j (e.val.symm w)))) z
  overlap : ∀ (e g : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ g.val.source →
    ∀ v : E (j (e.val.symm z)),
      T e (j (e.val.symm z)) v * chartJac e g z ^ m = T g (j (e.val.symm z)) v
  action : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ t,
    Φ t (e.val.symm z) ∈ e.val.source →
      let F := e.val ∘ Φ t ∘ e.val.symm
      ∀ v : E (j (e.val.symm z)),
        T e (Ψ t (j (e.val.symm z))) (L t (j (e.val.symm z)) v) =
          (LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap).det ^ m * T e (j (e.val.symm z)) v

variable {m : ℕ} {j : X → Y} {Φ : Flow ℝ X} {Ψ : Flow ℝ Y} {o : Y}
    {E : Y → Type*} [∀ y, AddCommMonoid (E y)] [∀ y, Module ℂ (E y)]
    {I : Type*} [Fintype I] {r : I → ℝ}

/-- Select one weight and express that same component in every chart.
The fibre action contributes the Jacobian power, and covariance of the
chosen section contributes the real character. -/
theorem AnticanonicalFamily.exists_coefficients
    (A : AnticanonicalFamily (n := n) m j Φ Ψ o E r)
    {d : ℕ} {ι : Y → Fin d → ℂ} {α : Fin d → ℝ}
    (hι : IsInducing ι) (ho : ι o = 0) (hα : ∀ i, 0 < α i)
    (hscale : ∀ y t i, ι (Ψ t y) i = (Real.exp (α i * t) : ℂ) * ι y i)
    (hequiv : ∀ t x, j (Φ t x) = Ψ t (j x)) :
    ∃ (i : I) (s : Chart n X → V → ℂ), (∀ y, A.σ i y ≠ 0) ∧
      (∀ e z, s e z = A.T e (j (e.val.symm z)) (A.σ i (j (e.val.symm z)))) ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (s e) z) ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target → s e z ≠ 0) ∧
      (∀ (e g : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ g.val.source →
        s e z * chartJac e g z ^ m = s g (g.val (e.val.symm z))) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ t, Φ t (e.val.symm z) ∈ e.val.source →
        let F := e.val ∘ Φ t ∘ e.val.symm
        s e (F z) = (Real.exp (r i * t) : ℂ) *
          (LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap).det ^ m * s e z := by
  obtain ⟨i, hi⟩ := Ψ.exists_nowhere_zero_eigensection hι ho hα hscale A.σ A.L r
    A.generates A.closed A.covariance
  let s (e : Chart n X) (z : V) := A.T e (j (e.val.symm z)) (A.σ i (j (e.val.symm z)))
  refine ⟨i, s, hi, fun _ _ ↦ rfl, A.holomorphic i, ?_, ?_, ?_⟩
  · intro e z hz h
    exact hi _ (A.injective e _ (e.val.map_target hz) (h.trans (map_zero _).symm))
  · intro e g z hz hx
    unfold s
    rw [g.val.left_inv hx]
    exact A.overlap e g z hz hx _
  · intro e z hz t ht F
    have h : j (e.val.symm (F z)) = Ψ t (j (e.val.symm z)) :=
      (congrArg j (e.val.left_inv ht)).trans (hequiv _ _)
    unfold s
    rw [h, A.covariance, map_smul, A.action e z hz t ht, smul_eq_mul, mul_assoc]

end LeanGeometry.Kahler
