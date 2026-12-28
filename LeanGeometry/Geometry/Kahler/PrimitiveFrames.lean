module

public import LeanGeometry.Geometry.Kahler.PrimitiveHorizontal
public import LeanGeometry.Geometry.Kahler.ProjectionCutoff
public import LeanGeometry.Geometry.Kahler.MixedRankOne
import Mathlib.LinearAlgebra.Projection

/-! # Frames for a submersion and a base cutoff

A surjective complex differential gives a pointwise product frame.
It puts the flat base form and the Levi form of every pulled-back
smooth base function in the required two horizontal blocks.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Function
open scoped ComplexOrder Manifold ContDiff

variable {n d r : ℕ}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "M(" k ")" => Matrix (Fin k) (Fin k) ℂ

/-- Complete a surjective complex differential to a product frame in
any prescribed ordering of the horizontal and vertical coordinates. -/
theorem exists_projection_frame (σ : Fin n ≃ Fin d ⊕ Fin r) (D : V(n) →L[ℂ] V(d))
    (hs : Surjective D) :
    ∃ J : M(n), Injective J.mulVec ∧
      LinearMap.toMatrix' D.toLinearMap * J = LinearMap.toMatrix' (horizontalProjection σ).toLinearMap := by
  let L := D.toLinearMap
  have hr : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hs
  have hd := L.finrank_range_add_finrank_ker
  rw [hr,finrank_top,Module.finrank_pi,Fintype.card_fin,Module.finrank_pi,
    Fintype.card_fin] at hd
  have h := Fintype.card_congr σ
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at h
  let K : V(r) ≃ₗ[ℂ] L.ker :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_pi,Fintype.card_fin]; omega)
  obtain ⟨q,hq⟩ := L.ker.exists_isCompl
  let U := LinearMap.equivProdOfSurjectiveOfIsCompl L (L.ker.projectionOnto q hq) hr
    (Submodule.range_projectionOnto hq) (by rw [Submodule.ker_projectionOnto]; exact hq)
  let v : V(n) →ₗ[ℂ] V(r) := LinearMap.pi fun j ↦ LinearMap.proj (σ.symm (.inr j))
  let P := (horizontalProjection σ).toLinearMap.prod (K.toLinearMap.comp v)
  let J := U.symm.toLinearMap.comp P
  have hP : Injective P := by
    intro x y he
    have h₁ : horizontalProjection σ x = horizontalProjection σ y := congrArg Prod.fst he
    have h₂ : v x = v y := K.injective (congrArg Prod.snd he)
    funext i
    obtain ⟨j,rfl⟩ := σ.symm.surjective i
    cases j with
    | inl j => exact congrFun h₁ j
    | inr j => exact congrFun h₂ j
  refine ⟨LinearMap.toMatrix' J,?_,?_⟩
  · intro x y he
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at he
    exact hP (U.symm.injective he)
  rw [← LinearMap.toMatrix'_comp]
  apply congrArg LinearMap.toMatrix'
  apply LinearMap.ext
  intro x
  exact congrArg Prod.fst (U.apply_symm_apply (P x))

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

/-- The flat base form pulled back to the total space is represented by
the Gram matrix of the differential. -/
theorem metricMatrix_flat_pullback (u : X → V(d))
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) :
    let J := LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap
    metricMatrix (∑ i, ddC n X (smoothProjectionSq u hu i)) e z = Jᴴ * J := by
  intro J
  let ev : ↥(closedForms n X) →ₗ[ℝ] M(n) :=
    { toFun := fun b ↦ metricMatrix b e z
      map_add' := fun a b ↦ metricMatrix_add a b e z
      map_smul' := fun c b ↦ metricMatrix_smul c b e z }
  have he (i : Fin d) : ev (ddC n X (smoothProjectionSq u hu i)) =
      vecMulVec (star (J i)) (J i) :=
    metricMatrix_ddC_sq u i _ (smoothProjectionSq_apply u hu i) e hz ((hu e z hz).of_le (by simp))
  change ev (∑ i, ddC n X (smoothProjectionSq u hu i)) = _
  rw [map_sum]
  simp only [he]
  ext i j
  simp [Matrix.sum_apply,Matrix.mul_apply]
  rfl

/-- Produce the two block identities needed for the smooth trace test,
from an actual holomorphic submersion. No choice of frames depending
measurably or smoothly on the base is needed. -/
theorem exists_frame_of_submersion (σ : Fin n ≃ Fin d ⊕ Fin r) (u : X → V(d))
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target → Surjective (fderiv ℂ (u ∘ e.val.symm) z))
    (χ : V(d) → ℝ) (hχ : ContDiff ℝ ∞ χ) (t : FunR) (ht : ∀ x, t x = χ (u x))
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) :
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    let Z := leviMatrix (fderiv ℝ (fderiv ℝ χ) (u (e.val.symm z)))
    (metricMatrix Q e z).PosSemidef ∧
      ∃ J : M(n), Injective J.mulVec ∧
        (Jᴴ * metricMatrix Q e z * J).submatrix σ.symm σ.symm = fromBlocks 1 0 0 0 ∧
        (Jᴴ * metricMatrix (ddC n X t) e z * J).submatrix σ.symm σ.symm = fromBlocks Z 0 0 0 := by
  intro Q Z
  let D := fderiv ℂ (u ∘ e.val.symm) z
  let R := LinearMap.toMatrix' D.toLinearMap
  obtain ⟨J,hJ,hR⟩ := exists_projection_frame σ D (hs e z hz)
  have hQ : metricMatrix Q e z = Rᴴ * R := metricMatrix_flat_pullback u hu e hz
  have hZ : metricMatrix (ddC n X t) e z = Rᴴ * Z * R := by
    rw [metricMatrix_ddC t e hz, show t ∘ e.val.symm = χ ∘ (u ∘ e.val.symm) from
      funext fun _ ↦ ht _]
    exact leviMatrix_comp_complex (hχ.of_le (by simp)).contDiffAt ((hu e z hz).of_le (by simp))
  refine ⟨hQ.symm ▸ posSemidef_conjTranspose_mul_self R,J,hJ,?_,?_⟩
  · have h := projection_blocks σ (1 : M(d))
    dsimp only at h
    rw [← hR,conjTranspose_mul,Matrix.mul_one] at h
    rw [hQ]
    simpa only [R,Matrix.mul_assoc] using h
  have h := projection_blocks σ Z
  dsimp only at h
  rw [← hR,conjTranspose_mul] at h
  rw [hZ]
  simpa only [R,Matrix.mul_assoc] using h

end LeanGeometry.Kahler
