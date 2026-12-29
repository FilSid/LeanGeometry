module

public import LeanGeometry.Bridges.Kahler.PrimitiveCriterion
public import LeanGeometry.Geometry.Kahler.RicciShrinker
public import LeanGeometry.Geometry.Kahler.ScalarTransport
import LeanGeometry.Bridges.Kahler.ShrinkerFlatBase
import LeanGeometry.Bridges.Kahler.ShrinkerHomogeneousBound
import LeanGeometry.Bridges.Kahler.SmoothVolumeTrace
import LeanGeometry.Geometry.Kahler.ShrinkerRealKoszul
import Mathlib.Tactic.Ring

/-! # Normalizing the potential in the supplied submersion coordinates

The first Bochner formula and the complete horizontal leaves give a
constant flat metric on the base. A horizontal isometry at a single point
identifies that metric with the standard one in the supplied coordinates.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter Set MeasureTheory
open Real (exp)
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

attribute [local instance] realEuclideanModel_manifold

local notation "V(" j ")" => (Fin j → ℂ)
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "B" => euclideanModelEquiv d

/-- For a proper homogeneous submersion with connected fibers and concave
projection densities, the rates equal the soliton scale. If its coordinates
are Euclidean on the horizontal space at one point, the rescaled potential
has the corresponding quadratic limit on the whole manifold. -/
theorem IsKahlerRicciShrinker.exists_radial_limit_of_normalized_submersion
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {π : X → V(d)} (hd : d ≤ n) (hπ : IsProperMap π) (ho : Function.Surjective π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (π ∘ e.val.symm) z)
    (hr : regularValues n d π id = univ) (hC : ∀ y, IsPreconnected (π ⁻¹' {y}))
    (rate : Fin d → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ (π ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
        (rate j : ℂ) * π (e.val.symm z) j)
    (hnorm : ∃ (e : Chart n X) (z : Fin n → ℂ), z ∈ e.val.target ∧ ∀ v,
      (∀ u, fderiv ℂ (π ∘ e.val.symm) z u = 0 → w.val e z ![u, Complex.I • v] = 0) →
      w.val e z ![v, Complex.I • v] = ∑ j, ‖fderiv ℂ (π ∘ e.val.symm) z v j‖ ^ 2)
    (hlog : HasConcaveProjectionDensities hs.positive
      (hs.positive.scalarTransport Φ (a * (n - d : ℕ))) π id d) :
    (∀ j, rate j = a) ∧ ∃ c : ℝ, TendstoLocallyUniformly
      (fun t x ↦ exp (-2 * a * t) * (f (Φ t x) + c))
      (fun x ↦ (a / 2) * ∑ j, ‖π x j‖ ^ 2) atTop := by
  let τ : Fin n ≃ Fin d ⊕ Fin (n - d) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_sum, Nat.add_sub_of_le hd])
  obtain ⟨b, G, p, hp, hl, -, -, hG, hlim⟩ :=
    hs.smooth_limit_of_regular_fibers hR Φ hγ τ hπ ho (continuous_id (X := V(d))) hh
      (fun _ ↦ ae_of_all _ fun _ ↦ by rw [hr]; exact mem_univ _) (fun y _ ↦ hC y)
      (by
        intro _ e z hz _
        obtain ⟨C, hC₀, h⟩ := hs.homogeneous_differential_bound hR Φ hγ hh rate hRate
          (isCompact_singleton (x := e.val.symm z))
        exact ⟨C, hC₀, h e z hz (mem_singleton _)⟩) (fun _ ↦ hlog)
  have hsub (e : Chart n X) z (hz : z ∈ e.val.target) :
      Function.Surjective (fderiv ℂ (π ∘ e.val.symm) z) := by
    have hreg : π (e.val.symm z) ∈ regularValues n d π id := by rw [hr]; exact mem_univ _
    exact hreg.2 (OpenPartialHomeomorph.refl V(d))
      ⟨mem_univ _, contDiffAt_id, id, contDiffAt_id, EventuallyEq.rfl⟩ e z hz rfl
  obtain ⟨H, -, hf, -, hiso, -, -, hrate, A, hA, hquad⟩ :=
    hs.exists_flat_base_of_smooth_limit hR Φ hγ hπ ho hh hsub hC rate hRate hp hl hG
      (fun e ↦ (hlim e).1) (fun e z hz ↦
        ⟨((hlim e).2 z hz).1, ((hlim e).2 z hz).2.1, ((hlim e).2 z hz).2.2.1⟩)
  obtain ⟨e, z, hz, hn⟩ := hnorm
  let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
  let D := fderiv ℂ (π ∘ e.val.symm) z
  obtain ⟨-, hBij, hpair⟩ := hiso e z hz
  have hP : P ^ 2 = P := ((hlim e).2 z hz).1
  have hy : S (T z) ∈ e.val.target := by rwa [ContinuousLinearEquiv.symm_apply_apply]
  have hnormA (q : V(d)) : ∑ j, ‖A q j‖ ^ 2 = ∑ j, ‖q j‖ ^ 2 := by
    obtain ⟨v, hv, hvD⟩ := hBij.surjOn (mem_univ q)
    have hvP : P *ᵥ v = v := by
      obtain ⟨u, rfl⟩ := hv
      rw [mulVec_mulVec, ← sq, hP]
    have hv0 (u : V(n)) (hu : D u = 0) : w.val e z ![u, Complex.I • v] = 0 := by
      have hsymm : w.val e z ![u, Complex.I • v] = w.val e z ![v, Complex.I • u] := by
        simpa only [chartRealMetric, realMetricPairing_apply,
          ContinuousLinearEquiv.symm_apply_apply] using chartRealMetric_symm w e hy (T u) (T v)
      have h := (hpair v u hvP).trans (hA _ _ _)
      change w.val e z ![v, Complex.I • u] = ⟪B (A (D v)), B (A (D u))⟫ at h
      rw [hsymm, h, hu, map_zero, map_zero, inner_zero_right]
    have h := (hpair v v hvP).trans (hA _ _ _)
    change w.val e z ![v, Complex.I • v] = ⟪B (A (D v)), B (A (D v))⟫ at h
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq] at h
    change w.val e z ![v, Complex.I • v] = ∑ j, ‖A (D v) j‖ ^ 2 at h
    have hvnorm : w.val e z ![v, Complex.I • v] = ∑ j, ‖D v j‖ ^ 2 := hn v hv0
    change D v = q at hvD
    simpa only [hvD] using h.symm.trans hvnorm
  refine ⟨hrate, b, ?_⟩
  have hGπ : (fun x ↦ (a / 2) * ∑ j, ‖π x j‖ ^ 2) = ⇑G := by
    funext x
    have h : 2 * (G x / a) = ∑ j, ‖π x j‖ ^ 2 := by
      rw [← hp x, hf x, hquad, hnormA]
    rw [← h]
    calc
      (a / 2) * (2 * (G x / a)) = (G x / a) * a := by ring
      _ = G x := div_mul_cancel₀ _ hs.scale_pos.ne'
  rw [hGπ]
  exact hl

end LeanGeometry.Kahler
