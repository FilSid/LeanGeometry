module

public import LeanGeometry.Geometry.Kahler.CartierFamily
public import Mathlib.LinearAlgebra.Determinant

/-! # Jacobian factors for the anticanonical tensor power

An anticanonical tensor of power `m` acts on `m` top alternating forms.
Changing coordinates or transporting the tensor pulls each form back
along the corresponding derivative. Evaluating on the standard volume
form in all arguments gives scalar coefficients and produces the
required powers of the complex Jacobian.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Topology
open scoped ContDiff

variable {n m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] {G : Type*} [CommGroup G]
    {R M : Type*} [CommRing R] [Algebra ℂ R]
    [AddCommGroup M] [Module ℂ M] [Module R M]

local notation "V" => (Fin n → ℂ)
local notation "TopForm" => (V [⋀^Fin n]→ₗ[ℂ] ℂ)
local notation "vol" => (Module.Basis.det (Pi.basisFun ℂ (Fin n)))

private theorem det_pullback (D : V →ₗ[ℂ] V) :
    (vol).compLinearMap D = (LinearMap.toMatrix' D).det • vol := by
  apply AlternatingMap.ext
  intro v
  change vol (D ∘ v) = _
  rw [Module.Basis.det_comp, LinearMap.det_toMatrix']
  rfl

private theorem jacobian_power (U : MultilinearMap (RingHom.id ℂ) (fun _ : Fin m ↦ TopForm) ℂ)
    (D : V →ₗ[ℂ] V) :
    U (fun _ ↦ (vol).compLinearMap D) =
      (LinearMap.toMatrix' D).det ^ m * U (fun _ ↦ vol) := by
  simp only [det_pullback]
  simpa using U.map_smul_univ (fun _ ↦ (LinearMap.toMatrix' D).det) (fun _ ↦ vol)

private theorem eq_zero_of_det_zero (U : MultilinearMap (RingHom.id ℂ) (fun _ : Fin m ↦ TopForm) ℂ)
    (h : U (fun _ ↦ vol) = 0) : U = 0 := by
  apply MultilinearMap.ext
  intro v
  have e : v = (fun i ↦ v i (Pi.basisFun ℂ (Fin n)) • vol) :=
    funext fun i ↦ (v i).eq_smul_basis_det (Pi.basisFun ℂ (Fin n))
  change U v = 0
  rw [e, U.map_smul_univ (fun i ↦ v i (Pi.basisFun ℂ (Fin n))) (fun _ ↦ vol), h, smul_zero]

/-- The smooth restriction of the Cartier module as multilinear
tensors, natural under chart change and dilation. -/
structure CartierTensor (m : ℕ) (j : X → Y) (Φ : Flow ℝ X) (Ψ : Flow ℝ Y)
    (χ : Y → R →ₐ[ℂ] ℂ) (δ : ℝ → G) (B : G →* Module.End ℂ M) where
  tensor : Chart n X → Y → M →ₗ[ℂ] MultilinearMap (RingHom.id ℂ) (fun _ : Fin m ↦ TopForm) ℂ
  linear : ∀ e y (a : R) s, tensor e y (a • s) = χ y a • tensor e y s
  nonzero : ∀ (e : Chart n X) x, x ∈ e.val.source → tensor e (j x) ≠ 0
  holomorphic : ∀ s α (e : Chart n X) z, z ∈ e.val.target →
    ContDiffAt ℂ ω (fun w ↦ tensor e (j (e.val.symm w)) s α) z
  overlap : ∀ (e g : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ g.val.source →
    let D := (fderiv ℂ (g.val ∘ e.val.symm) z).toLinearMap
    ∀ s α, tensor g (j (e.val.symm z)) s α =
      tensor e (j (e.val.symm z)) s (fun i ↦ (α i).compLinearMap D)
  pullback : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ t,
    Φ t (e.val.symm z) ∈ e.val.source →
      let D := (fderiv ℂ (e.val ∘ Φ t ∘ e.val.symm) z).toLinearMap
      ∀ s α, tensor e (Ψ t (j (e.val.symm z))) s α =
        tensor e (j (e.val.symm z)) (B (δ t) s) (fun i ↦ (α i).compLinearMap D)

variable {j : X → Y} {Φ : Flow ℝ X} {Ψ : Flow ℝ Y}
    {χ : Y → R →ₐ[ℂ] ℂ} {δ : ℝ → G} {B : G →* Module.End ℂ M}

/-- Read off scalar coefficients. The two Jacobian laws follow from
the action on top alternating forms. -/
@[expose] noncomputable def CartierTensor.toCharts (C : CartierTensor (n := n) m j Φ Ψ χ δ B) :
    CartierCharts (n := n) m j Φ Ψ χ δ B where
  coeff e y := {
    toFun := fun s ↦ C.tensor e y s (fun _ ↦ vol)
    map_add' := fun s u ↦ by rw [map_add]; rfl
    map_smul' := fun c s ↦ by rw [map_smul]; rfl }
  linear e y a s := by
    change C.tensor e y (a • s) _ = _
    rw [C.linear]
    rfl
  nonzero e x hx := by
    intro h
    apply C.nonzero e x hx
    apply LinearMap.ext
    intro s
    exact eq_zero_of_det_zero _ (DFunLike.congr_fun h s)
  holomorphic s e z hz := C.holomorphic s (fun _ ↦ vol) e z hz
  overlap e g z hz hg s := by
    change C.tensor e (j (e.val.symm z)) s (fun _ ↦ vol) * chartJac e g z ^ m =
      C.tensor g (j (e.val.symm z)) s (fun _ ↦ vol)
    rw [C.overlap e g z hz hg, jacobian_power, mul_comm]
    rfl
  pullback e z hz t ht s := by
    change C.tensor e (Ψ t (j (e.val.symm z))) s (fun _ ↦ vol) = _
    rw [C.pullback e z hz t ht, jacobian_power]
    rfl

end LeanGeometry.Kahler
