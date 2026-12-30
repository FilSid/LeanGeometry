module

public import LeanGeometry.Bridges.Kahler.KahlerSymplectic
public import LeanGeometry.Geometry.Kahler.FlowPairing
public import LeanGeometry.Geometry.Kahler.RotatedGradientTrajectory
public import TauCeti.Geometry.Symplectic.Manifold.EquivariantDarboux
import LeanGeometry.Bridges.Kahler.RotatedGradientPairing

/-! # Hamiltonians and equivariant Darboux charts of Kähler actions

The convention here is that the rotated gradient generates a flow with contraction
equal to the negative differential of its potential. The pullback comparison
transfers preservation of the chart pairings to the same real two-form.
-/

public section
namespace LeanGeometry.Kahler

open KAWA TauCeti Set
open scoped ContDiff Manifold

attribute [local instance] KAWA.real_smooth_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)
local notation "IC" => 𝓘(ℂ, V)
local notation "J" => 𝓘(ℝ, V)

variable (w : ↥(closedForms n X))

/-- A smooth holomorphic map preserving the chart pairings preserves the two-form as a
smooth differential form on the real manifold. -/
theorem mpullback_kahlerTwoForm {P : X → X} (hs : ContMDiff J J ∞ P)
    (hh : ContMDiff IC IC ω P) (hp : ∀ (e : Chart n X) z, z ∈ e.val.target →
      ∀ u v, pullbackPairing w P e z u v = w.val e z ![u, v]) :
    SmoothForm.mpullback P hs (kahlerTwoForm w) = kahlerTwoForm w := by
  apply SmoothBundleForm.ext_eval₂
  intro x u v
  let e := achart V x
  let q := achart V (P x)
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hq : P (e.val.symm (e.val x)) ∈ q.val.source := by
    rw [e.val.left_inv hx]
    exact mem_chart_source _ _
  have hd := (contDiffAt_comp_charts hh e q hz hq).differentiableAt (by simp)
  have h := hp e _ hz u v
  erw [pullbackPairing_apply w hh.continuous e q hz hq hd, Function.comp_apply,
    Function.comp_apply, e.val.left_inv hx] at h
  rw [SmoothForm.eval₂_mpullback, kahlerTwoForm_eval₂, kahlerTwoForm_eval₂,
    (hs.mdifferentiable (by simp) x).mfderiv_abuse, ModelWithCorners.range_eq_univ,
    fderivWithin_univ]
  change w.val q (q.val (P x)) ![fderiv ℝ (q.val ∘ P ∘ e.val.symm) (e.val x) u,
    fderiv ℝ (q.val ∘ P ∘ e.val.symm) (e.val x) v] = _
  erw [hd.fderiv_restrictScalars ℝ]
  exact h

variable {w}

/-- The contraction of the Kähler form with the rotated gradient is minus the differential
on real tangent vectors. -/
theorem IsPositiveForm.kahlerTwoForm_rotated_gradient (hw : IsPositiveForm w)
    (u : C^∞⟮J, X; ℝ⟯) (x : X) (v : TangentSpace J x) :
    (kahlerTwoForm w).eval₂ x
      (Complex.I • hw.chartGradient u (achart V x) (chartAt V x x)) v = -mvfderiv J u x v := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  obtain ⟨A, _, ha⟩ := (w.property.2.1 e _ hz).2.2
  erw [kahlerTwoForm_eval₂, mvfderiv_apply_eq_mfderiv_apply,
    (u.contMDiff.mdifferentiable (by simp) x).mfderiv_abuse, ModelWithCorners.range_eq_univ,
    fderivWithin_univ]
  change w.val e (e.val x) ![Complex.I • hw.chartGradient u e (e.val x), v] =
    -fderiv ℝ (u ∘ e.val.symm) (e.val x) v
  erw [← hw.chartGradient_pairing u e hz, ha, ha, star_smul, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, Complex.star_def, Complex.conj_I, neg_smul,
    Complex.neg_im, mul_neg]

/-- The actual velocity of a rotated-gradient trajectory obeys the same Hamiltonian
equation at each time. -/
theorem IsPositiveForm.IsRotatedGradientCurveOn.kahlerTwoForm_mfderiv
    {hw : IsPositiveForm w} {u : C^∞⟮J, X; ℝ⟯} {γ : ℝ → X} {s : Set ℝ}
    (hγ : hw.IsRotatedGradientCurveOn u γ s) {t : ℝ} (ht : t ∈ s)
    (v : TangentSpace J (γ t)) :
    (kahlerTwoForm w).eval₂ (γ t) (mfderiv 𝓘(ℝ) J γ t (1 : ℝ)) v = -mvfderiv J u (γ t) v := by
  let b := Complex.I • hw.chartGradient u (achart V (γ t)) (chartAt V (γ t) (γ t))
  have hd : HasMFDerivAt 𝓘(ℝ) J γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (b : TangentSpace J (γ t))) :=
    ⟨(hγ t ht).1, ((hγ t ht).2 (achart V (γ t))
      (mem_chart_source _ _)).hasFDerivAt.hasFDerivWithinAt⟩
  have he : mfderiv 𝓘(ℝ) J γ t (1 : ℝ) = b := by
    rw [hd.mfderiv]
    exact one_smul ℝ b
  rw [he]
  exact hw.kahlerTwoForm_rotated_gradient u (γ t) v

variable {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless] [TopologicalSpace G] [ChartedSpace HG G]
    [IsManifold IG ∞ G] [Group G] [IsTopologicalGroup G] [CompactSpace G] [MulAction G X]
    [ContMDiffSMul IG 𝓘(ℝ, Fin n → ℂ) ∞ G X]

include IG in
/-- At a common fixed point of a compact smooth action preserving the holomorphic chart
pairings, a single Darboux chart makes the Kähler form constant and the action linear. -/
theorem IsPositiveForm.exists_equivariant_darbouxChart (hw : IsPositiveForm w)
    (hh : ∀ g : G, ContMDiff IC IC ω (fun x : X ↦ g • x))
    (hp : ∀ (g : G) (e : Chart n X) z, z ∈ e.val.target →
      ∀ u v, pullbackPairing w (fun x : X ↦ g • x) e z u v = w.val e z ![u, v])
    {p : X} (hfix : ∀ g : G, g • p = p) :
    ∃ c : PartialDiffeomorph J J X V ∞, p ∈ c.source ∧ c p = 0 ∧
      (∀ g : G, ∀ x ∈ c.source,
        g • x ∈ c.source ∧ c (g • x) = mfderiv J J (g • ·) p (c x)) ∧
      (∀ x ∈ c.source, ∀ u v : TangentSpace J x,
        (kahlerTwoForm w).eval₂ x u v =
          (kahlerTwoForm w).eval₂ p (mvfderiv J c x u) (mvfderiv J c x v)) ∧
      ∀ x ∈ c.source,
        (∀ g : G, g • x = x) ↔ ∀ g : G, mfderiv J J (g • ·) p (c x) = c x := by
  obtain ⟨c, hcp, hc0, he, hω, hfixed⟩ :=
    hw.isSymplectic_kahlerTwoForm.exists_equivariant_darbouxChart (IG := IG)
      (fun g ↦ mpullback_kahlerTwoForm w
        (ContMDiffSMul.contMDiff_const_smul (I := IG) g) (hh g) (hp g)) hfix
  refine ⟨c, hcp, hc0, he, fun x hx u v ↦ ?_, hfixed⟩
  exact (hω x hx u v).trans
    (hw.isSymplectic_kahlerTwoForm.isNondegenerate.symplecticFormAt_apply p _ _)

end LeanGeometry.Kahler
