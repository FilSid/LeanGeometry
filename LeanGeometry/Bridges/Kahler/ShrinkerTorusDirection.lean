module

public import LeanGeometry.Bridges.Kahler.ShrinkerCompactAbelianTorus
public import LeanGeometry.Topology.TorusDirection
import LeanGeometry.Bridges.Kahler.ShrinkerFiniteCover
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-! # Effective circle directions on a noncompact Kähler shrinker

The torus of the rotated gradient has positive dimension, since a stationary flow
would make the proper potential constant. Approximate its real direction inside
this same torus by positive multiples of primitive circle generators.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Set Multiplicative
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [ConnectedSpace X] [NoncompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)

/-- A noncompact shrinker's rotated gradient flow cannot be stationary everywhere. -/
theorem not_forall_rotated_gradient_eq_self (hs : IsKahlerRicciShrinker w f a)
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ) :
    ¬ ∀ t x, Φ t x = x := by
  intro h
  let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
  have hd := f.contMDiff.mdifferentiable (by simp)
  have hz (x : X) : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) f x = 0 := by
    let e : Chart n X := achart V x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have hconst : hs.positive.IsRotatedGradientCurveOn f (fun _ ↦ x) univ := by
      simpa only [h] using hγ x
    have hvel : Complex.I • hs.positive.chartGradient f e (e.val x) = 0 :=
      ((hconst 0 trivial).2 e hx).unique (hasDerivAt_const 0 (e.val x))
    have hgrad := (smul_eq_zero.mp hvel).resolve_left Complex.I_ne_zero
    rw [mfderiv, ite_eq_left (hd x), ModelWithCorners.range_eq_univ, fderivWithin_univ]
    change fderiv ℝ (f ∘ e.val.symm) (e.val x) = 0
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [← hs.positive.chartGradient_pairing f e (e.val.map_source hx), hgrad]
    exact (w.val e (e.val x)).map_coord_zero (0 : Fin 2) rfl
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  apply (hs.isCompact_sublevel_potential (f x)).ne_univ
  exact eq_univ_of_forall fun y ↦ (hd.apply_eq_of_mfderiv_eq_zero hz y x).le

/-- The isometric closure of a noncompact shrinker's rotated gradient flow
has at least one circle factor in any torus coordinates. -/
theorem rotated_gradient_torus_dim_pos (hs : IsKahlerRicciShrinker w f a)
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ) :
    letI := hs.positive.toEMetricSpace
    ∀ (hi : ∀ t, Isometry (Φ t)) {m : ℕ},
      (isometricFlowClosure Φ hi ≃ₜ* (Fin m → Circle)) → 0 < m := by
  let := hs.positive.toEMetricSpace
  intro hi m e
  apply Nat.pos_of_ne_zero
  intro hm
  subst m
  apply hs.not_forall_rotated_gradient_eq_self Φ hγ
  intro t x
  have ht : isometricFlowClosure.time Φ hi (ofAdd t) = 1 :=
    e.injective (Subsingleton.elim _ _)
  exact (isometricFlowClosure.time_smul Φ hi (ofAdd t) x).symm.trans
    (by rw [ht, one_smul])

/-- A noncompact Kähler shrinker admits effective circles of holomorphic isometries
preserving the potential with rescaled generators arbitrarily close to the rotated
gradient direction in its torus. -/
theorem exists_rotated_gradient_torus_circle (hs : IsKahlerRicciShrinker w f a) :
    letI := hs.positive.toEMetricSpace
    ∃ (Φ : Flow ℝ X) (hi : ∀ t, Isometry (Φ t)) (m : ℕ)
      (e : isometricFlowClosure Φ hi ≃ₜ* (Fin m → Circle)) (ξ : Fin m → ℝ),
      (∀ x, hs.positive.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      0 < m ∧ DenseRange (torusOneParameter ξ) ∧
      (∀ t, e.symm (torusOneParameter ξ t) = isometricFlowClosure.time Φ hi t) ∧
      (∀ g : isometricFlowClosure Φ hi, ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, V) ω (fun x : X ↦ g • x) ∧
        ∀ x : X, f (g • x) = f x) ∧
      ∀ U ∈ 𝓝 ξ, ∃ (c : ℝ) (v : Fin m → ℤ) (γ : Circle →ₜ* isometricFlowClosure Φ hi),
        0 < c ∧ Finset.univ.gcd v = 1 ∧ (c • fun i ↦ (v i : ℝ)) ∈ U ∧
        Function.Injective γ ∧ (∀ z i, e (γ z) i = z ^ v i) ∧
        ∀ t : ℝ, γ (Circle.exp (t * c)) =
          e.symm (torusOneParameter (c • fun i ↦ (v i : ℝ)) (ofAdd t)) := by
  let := hs.positive.toEMetricSpace
  obtain ⟨Φ, hi, -, hγ, -, ha, m, e, ρ, hd, ht, -⟩ := hs.exists_rotated_gradient_torus
  have hm := hs.rotated_gradient_torus_dim_pos Φ hγ hi e
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ξ, rfl, -⟩ := existsUnique_torusOneParameter ρ
  exact ⟨Φ, hi, m, e, ξ, hγ, hm, hd, ht, ha,
    fun _ hU ↦ exists_injective_circle_of_torus_coordinates e ξ hU⟩

end LeanGeometry.Kahler.IsKahlerRicciShrinker
