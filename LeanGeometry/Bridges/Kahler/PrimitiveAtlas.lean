module

public import LeanGeometry.Bridges.Kahler.VolumeEquality
public import LeanGeometry.Geometry.Kahler.PrimitiveCover
public import LeanGeometry.Geometry.Kahler.PrimitiveTransport
public import LeanGeometry.Geometry.Kahler.ComponentPotential

/-! # Horizontal determinant equality on an open cover

The determinant equalities can be proved independently on open
submanifolds. At each point only one adapted frame in one ambient
chart is needed. Its image under change of coordinates gives a frame
in every other chart containing the point.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter MeasureTheory Set TopologicalSpace
open scoped Manifold ContDiff ComplexOrder Topology

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

/-- Obtain the global determinant equality from an open cover of full
measure and frame identities for the restricted forms in the preferred
charts of every member of the cover. -/
theorem horizontalVolumeEquality_of_cover (hw : IsPositiveForm w) (Φ : Flow ℝ X) (a : ℝ)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
      DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (hm : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
      let H (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t)
    (σ : Fin n ≃ Fin d ⊕ Fin r)
    {ι : Type*} (U : ι → Opens X)
    (hcover : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      ∃ i, (euclideanChart e).symm y ∈ U i)
    (h : ∀ i (x : U i), ∀ᵐ y ∂volume.restrict (potentialDomain (achart V x) ⊤),
      letI : Nonempty (U i) := ⟨x⟩
      let z := (euclideanModelEquiv n).symm y
      ∃ (J : Matrix (Fin n) (Fin n) ℂ) (β : Matrix (Fin d) (Fin d) ℂ),
        Function.Injective J.mulVec ∧
        let L := limUnder atTop (rescaledMetricMatrix w Φ a (achart V x.val) z)
        let W := metricMatrix (restrictClosed w (U i)) (achart V x) z
        let T := (Jᴴ * W * J).submatrix σ.symm σ.symm
        (Jᴴ * L * J).submatrix σ.symm σ.symm = fromBlocks β 0 0 0 ∧
        T.det.re = T.toBlocks₂₂.det.re * β.det.re) :
    HasHorizontalVolumeEquality w Φ a σ := by
  let A := fun e z ↦ limUnder atTop (rescaledMetricMatrix w Φ a e z)
  let P := fun x : X ↦ ∃ (q : Chart n X) (z : V) (J : Matrix (Fin n) (Fin n) ℂ)
      (β : Matrix (Fin d) (Fin d) ℂ), z ∈ q.val.target ∧ q.val.symm z = x ∧
        Function.Injective J.mulVec ∧
        let T := (Jᴴ * metricMatrix w q z * J).submatrix σ.symm σ.symm
        (Jᴴ * A q z * J).submatrix σ.symm σ.symm = fromBlocks β 0 0 0 ∧
        T.det.re = T.toBlocks₂₂.det.re * β.det.re
  have hp (i : ι) (x : U i) : ∀ᵐ y ∂volume.restrict (potentialDomain (achart V x) ⊤),
      P ((euclideanChart (achart V x)).symm y).val := by
    let : Nonempty (U i) := ⟨x⟩
    let e := achart V x
    let q := achart V x.val
    filter_upwards [h i x,ae_restrict_mem (potentialDomain e ⊤).isOpen.measurableSet] with y hy hyD
    let z := (euclideanModelEquiv n).symm y
    have hz : z ∈ e.val.target := hyD.1
    have hq : z ∈ q.val.target := q.val.subtypeRestr_target_subset ⟨x⟩ hz
    obtain ⟨J,β,hJ,hL,hT⟩ := hy
    refine ⟨q,z,J,β,hq,(q.val.subtypeRestr_symm_apply ⟨x⟩ hz).symm,hJ,hL,?_⟩
    have hW : metricMatrix (restrictClosed w (U i)) e z = metricMatrix w q z := by
      unfold metricMatrix
      rw [restrictClosed_chart w e q rfl hz]
    rw [← hW]
    exact hT
  intro e
  filter_upwards [ae_potentialDomain_of_open_cover U hcover hp e,
    ae_restrict_mem (potentialDomain e ⊤).isOpen.measurableSet] with y hy hyD
  intro z
  obtain ⟨q,p,J,β,hp,he,hJ,hL,hT⟩ := hy
  change q.val.symm p = e.val.symm z at he
  have hz : z ∈ e.val.target := hyD.1
  have hx : q.val.symm p ∈ e.val.source := he.symm ▸ e.val.map_target hz
  have he' : e.val (q.val.symm p) = z := by rw [he,e.val.right_inv hz]
  let R := LinearMap.toMatrix' (fderiv ℂ (e.val ∘ q.val.symm) p).toLinearMap
  have hu : Function.Injective R.mulVec := by
    have hj := (hw.posDef q hp).det_pos.ne'
    rw [metricMatrix_change w q e hp hx,det_mul] at hj
    exact Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hj)))
  have hR : A q p = Rᴴ * A e z * R := by
    have hh := rescaledMetricMatrix_limit_change w Φ a hd hm q e hp hx
    dsimp only [Function.comp_apply] at hh
    rwa [he'] at hh
  have hW : metricMatrix w q p = Rᴴ * metricMatrix w e z * R := by
    rw [metricMatrix_change w q e hp hx,he']
  refine ⟨R * J,β,?_,?_,?_⟩
  · intro u v huv
    rw [← mulVec_mulVec,← mulVec_mulVec] at huv
    exact hJ (hu huv)
  · rw [hR] at hL
    simpa only [conjTranspose_mul,Matrix.mul_assoc] using hL
  · rw [hW] at hT
    simpa only [conjTranspose_mul,Matrix.mul_assoc] using hT

end LeanGeometry.Kahler
