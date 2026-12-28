module

public import LeanGeometry.Geometry.Kahler.PrimitiveMatrix
public import LeanGeometry.Geometry.Kahler.FiberRegular
public import LeanGeometry.Geometry.Complex.RealModel
public import Mathlib.Topology.Sets.Opens

/-! # Positivity of the section matrix from an ambient lower bound

The embedding of the base has a local left inverse in each regular
chart. Its composition with the section is the identity, so the
ambient differential of the projection is injective on section
directions. A pointwise estimate uniform in positive time therefore
suffices for strict positivity of the limiting section matrix.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology ComplexOrder

variable {n d m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {π : X → Y} {p : Y → Fin m → ℂ}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "q" => euclideanModelEquiv d

/-- The pulled-back limiting matrix is positive definite and has
strictly positive determinant on a regular chart admitting a section. -/
theorem section_limit_posDef (w : ↥(closedForms n X)) (Φ : Flow ℝ X) (a : ℝ)
    (hm : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V(n),
      let H (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((p ∘ π) ∘ e.val.symm) z)
    (hbound : ∀ (e : Chart n X) z, z ∈ e.val.target →
      π (e.val.symm z) ∈ regularValues n d π p → ∃ C > (0 : ℝ), ∀ v t, 0 ≤ t →
        ‖fderiv ℂ ((p ∘ π) ∘ e.val.symm) z v‖ ^ 2 ≤
          C * (star v ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ v)).re)
    (g : OpenPartialHomeomorph Y V(d)) (B : Opens E) (e : Chart n X) (R : V(d) → V(n))
    (hB : ∀ y ∈ B, let z := (euclideanModelEquiv d).symm y
      z ∈ g.target ∧ g.symm z ∈ regularValues n d π p ∧ IsEmbeddedChartAt p g (g.symm z) ∧
      R z ∈ e.val.target ∧ ContDiffAt ℂ ω R z ∧ π (e.val.symm (R z)) = g.symm z)
    {y : E} (hy : y ∈ B) :
    let z := (euclideanModelEquiv d).symm y
    let J := LinearMap.toMatrix' (fderiv ℂ R z).toLinearMap
    let L := limUnder atTop (rescaledMetricMatrix w Φ a e (R z))
    (Jᴴ * L * J).PosDef ∧ 0 < (Jᴴ * L * J).det.re := by
  intro z J L
  obtain ⟨hz,hr,hg,hR,hR',he⟩ := hB y hy
  let F := (p ∘ π) ∘ e.val.symm
  obtain ⟨l,hl,hl'⟩ := hg.2.2
  have hl₀ : DifferentiableAt ℂ l (F (R z)) := by
    change DifferentiableAt ℂ l (p (π (e.val.symm (R z))))
    rw [he]
    exact hl.differentiableAt (by simp)
  have hcomp : l ∘ F ∘ R =ᶠ[𝓝 z] id := by
    have hY : q z ∈ B := by rwa [show q z = y from (euclideanModelEquiv d).apply_symm_apply _]
    filter_upwards [((euclideanModelEquiv d).continuous.continuousAt.eventually
      (B.isOpen.eventually_mem hY)),hl'.comp_tendsto (g.continuousAt_symm hz).tendsto] with u hu hu'
    have h := hB _ hu
    dsimp only at h
    rw [(euclideanModelEquiv d).symm_apply_apply] at h
    change l (p (π (e.val.symm (R u)))) = u
    rw [h.2.2.2.2.2]
    exact hu'.trans (g.right_inv h.1)
  have hF : DifferentiableAt ℂ F (R z) := (hh e _ hR).differentiableAt (by simp)
  have hR₀ : DifferentiableAt ℂ R z := hR'.differentiableAt (by simp)
  have hleft (v : V(d)) : fderiv ℂ l (F (R z)) (fderiv ℂ F (R z) (fderiv ℂ R z v)) = v := by
    have h := hcomp.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp z hl₀ (hF.comp z hR₀),fderiv_comp z hF hR₀,fderiv_id] at h
    exact DFunLike.congr_fun h v
  obtain ⟨C,hC,hbound'⟩ := hbound e _ hR (he.symm ▸ hr)
  obtain ⟨ht,hL,_⟩ := tendsto_rescaledMetricMatrix w Φ a e hR (hm e _ hR)
  have hHerm : (Jᴴ * L * J).IsHermitian := (hL.conjTranspose_mul_mul_same J).isHermitian
  suffices hp : (Jᴴ * L * J).PosDef from ⟨hp,(Complex.pos_iff.mp hp.det_pos).1⟩
  refine PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ Complex.pos_iff.mpr ⟨?_,
    (Complex.conj_eq_iff_im.mp (star_hermitian_pairing hHerm v v)).symm⟩
  let u := fderiv ℂ R z v
  have hu : fderiv ℂ F (R z) u ≠ 0 := by
    intro h
    have he' := hleft v
    rw [show fderiv ℂ F (R z) (fderiv ℂ R z v) = 0 from h,map_zero] at he'
    exact hv he'.symm
  have hc : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦
      C * (star u ⬝ᵥ (M *ᵥ u)).re) := by fun_prop
  have hM : ‖fderiv ℂ F (R z) u‖ ^ 2 ≤ C * (star u ⬝ᵥ (L *ᵥ u)).re := by
    exact ge_of_tendsto (hc.continuousAt.tendsto.comp ht)
      ((eventually_ge_atTop (0 : ℝ)).mono (hbound' u))
  have hJ : J *ᵥ v = u := LinearMap.toMatrix'_mulVec _ v
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec (star v) Jᴴ,← star_mulVec,hJ]
  exact (mul_pos_iff_of_pos_left hC).mp ((pow_pos (norm_pos_iff.mpr hu) 2).trans_le hM)

end LeanGeometry.Kahler
