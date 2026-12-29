module

public import LeanGeometry.Geometry.Kahler.RicciShrinker
public import LeanGeometry.Geometry.Kahler.GradientTrajectory
public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import LeanGeometry.Bridges.Kahler.PrimitiveLimit
import LeanGeometry.Bridges.Kahler.RegularDescent
import LeanGeometry.Geometry.Kahler.SubmersionRegular
import LeanGeometry.Geometry.Complex.HolomorphicSubmersion
import TauCeti.Geometry.Manifold.Submersion.Basic
import Mathlib.Tactic.Ring

/-! # Smooth descent of the limiting potential

The maximum principle gives descent along compact connected regular fibers.
Once the potential is smooth on the total space, local sections of the
holomorphic submersion give smoothness on the base, as in Xu–Zhang §3.
-/

public section
namespace LeanGeometry.Kahler

open Filter Function KAWA Set IsManifold
open Real (exp)
open scoped ContDiff Manifold Topology

local notation "V(" j ")" => (Fin j → ℂ)
local notation "I(" j ")" => 𝓘(ℂ, V(j))

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] {Z : X → V(d)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

/-- Holomorphy in each chart suffices to give a holomorphic map into a
normed space. -/
theorem contMDiff_of_contDiffAt_comp_chart_symm {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Z : X → B}
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z) :
    ContMDiff I(n) 𝓘(ℂ, B) ω Z := by
  intro x
  let e := achart V(n) x
  have he : x ∈ e.val.source := mem_chart_source _ _
  have hd := contMDiffAt_of_mem_maximalAtlas
    (subset_maximalAtlas (I := I(n)) (n := ω) e.property) he
  have hc := (contMDiffAt_iff_contDiffAt.mpr (hh e _ (e.val.map_source he))).comp x hd
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.val.open_source.eventually_mem he] with y hy
  simp only [comp_apply, e.val.left_inv hy]

/-- A factor through a surjective holomorphic submersion to affine space is
real smooth whenever its pullback is real smooth. -/
theorem contDiff_of_holomorphic_submersion_factor
    (hhol : ContMDiff I(n) I(d) ω Z)
    (hsub : ∀ x, Surjective (mfderiv I(n) I(d) Z x))
    (ho : Surjective Z) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : X → F} {H : V(d) → F} (hp : ContMDiff 𝓘(ℝ, V(n)) 𝓘(ℝ, F) ∞ p)
    (hH : ∀ x, p x = H (Z x)) : ContDiff ℝ ∞ H := by
  rw [contDiff_iff_contDiffAt]
  intro y
  obtain ⟨x, rfl⟩ := ho y
  have h := (holomorphic_submersion_of_surjective_mfderiv hhol hsub x).isSubmersionAt
  obtain ⟨U, hU, hy, s, hsx, hs, hright⟩ := h.exists_contMDiffOn_section
  let e := achart V(n) x
  have he : x ∈ e.val.source := mem_chart_source _ _
  have hse : s (Z x) ∈ e.val.source := hsx.symm ▸ he
  have hs' := hs.contMDiffAt (hU.mem_nhds hy)
  have hchart := contMDiffAt_of_mem_maximalAtlas
    (subset_maximalAtlas (I := I(n)) (n := ω) e.property) hse
  have hsReal := ((contMDiffAt_iff_contDiffAt.mp (hchart.comp (Z x) hs')).of_le
    (m := ∞) (by simp)).restrict_scalars ℝ
  let : IsManifold 𝓘(ℝ, V(n)) ∞ X := real_smooth_manifold
  have hp' : ContDiffAt ℝ ∞ (p ∘ e.val.symm) (e.val x) := contMDiffAt_iff_contDiffAt.mp
    ((hp _).comp _ (contMDiffAt_symm_of_mem_maximalAtlas
      (subset_maximalAtlas (I := 𝓘(ℝ, V(n))) (n := ∞) e.property) (e.val.map_source he)))
  have hcomp : ContDiffAt ℝ ∞ ((p ∘ e.val.symm) ∘ (e.val ∘ s)) (Z x) := by
    apply ContDiffAt.comp _ _ hsReal
    simpa only [comp_apply, hsx] using hp'
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hU.eventually_mem hy,
    hs'.continuousAt.eventually (e.val.open_source.eventually_mem hse)] with z hz hz'
  change H z = p (e.val.symm (e.val (s z)))
  rw [e.val.left_inv hz', hH (s z), hright z hz]

variable [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

/-- The smooth normalized limit of the supplied gradient flow descends to a
smooth function on its regular base. Compactness and connectedness of the
fibers give constancy of the limiting potential on each fiber. -/
theorem IsKahlerRicciShrinker.exists_smooth_descended_limit
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hZ : IsProperMap Z) (ho : Surjective Z)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hsub : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Surjective (fderiv ℂ (Z ∘ e.val.symm) z))
    (hC : ∀ y, IsPreconnected (Z ⁻¹' {y}))
    {p G : FunR} {b : ℝ} (hp : ∀ x, p x = G x / a)
    (hlim : TendstoLocallyUniformly (fun t x ↦ exp (-2 * a * t) * (f (Φ t x) + b)) G atTop) :
    ∃ H : V(d) → ℝ, ContDiff ℝ ∞ H ∧ ∀ x, p x = H (Z x) := by
  have hhol := contMDiff_of_contDiffAt_comp_chart_symm hh
  have hsur (x : X) : Surjective (mfderiv I(n) I(d) Z x) := by
    rw [((hhol x).mdifferentiableAt (by simp)).mfderiv_abuse,
      ModelWithCorners.range_eq_univ, fderivWithin_univ]
    let e := achart V(n) x
    exact hsub e _ (e.val.map_source (mem_chart_source _ _))
  obtain ⟨x, -⟩ := ho 0
  have hd : d ≤ n := by
    let e := achart V(n) x
    have he : x ∈ e.val.source := mem_chart_source _ _
    have hf := hsub e _ (e.val.map_source he)
    have h := LinearMap.finrank_le_finrank_of_surjective
      (f := (fderiv ℂ (Z ∘ e.val.symm) (e.val x)).toLinearMap) hf
    simpa only [Module.finrank_pi, Fintype.card_fin] using h
  let σ : Fin n ≃ Fin d ⊕ Fin (n - d) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_sum, Nat.add_sub_of_le hd])
  obtain ⟨c, Ψ, g, hδ, -, hg, hlim', hU, hddc, -, -, -, -, hm⟩ :=
    hs.exists_primitive_limit hR
  have hflow : Ψ = Φ := Flow.ext fun t x ↦
    (hδ x).eqOn (hγ x) isOpen_univ isPreconnected_univ (mem_univ 0)
      ((Ψ.map_zero_apply x).trans (Φ.map_zero_apply x).symm) (mem_univ t)
  rw [hflow] at hlim' hU hddc hm
  have hexp : Tendsto (fun t : ℝ ↦ exp (-2 * a * t)) atTop (𝓝 0) := by
    simpa only [comp_def, id_eq, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop (mul_pos zero_lt_two hs.scale_pos) tendsto_id)
  have hlimEq (x : X) : G x = g x := by
    have h₁ := (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x)
    have h₂ := (hlim'.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x)
    have h₃ := h₂.add (hexp.mul_const (b - c))
    rw [zero_mul, add_zero] at h₃
    exact tendsto_nhds_unique h₁ (h₃.congr' (Eventually.of_forall fun t ↦ by
      change exp (-2 * a * t) * (f (Φ t x) + c) + exp (-2 * a * t) * (b - c) =
        exp (-2 * a * t) * (f (Φ t x) + b)
      ring))
  have hr := regularValues_id_eq_univ hhol hsur
  obtain ⟨B, -, hB, -⟩ := exists_regular_descended_potential (p := id) w Φ hs.scale_pos hU hg hddc
    (fun e z hz v t ↦ ((hm e z hz v).2 t).1) σ
    (hZ.isClosedMap.isQuotientMap hZ.continuous ho) (S := univ) isOpen_univ
    (by rw [hr]) (fun e z hz _ ↦ hh e z hz)
    (fun _ _ ↦ hZ.isCompact_preimage isCompact_singleton) (fun y _ ↦ hC y)
  let H : V(d) → ℝ := fun y ↦ B y / a
  have hH (x : X) : p x = H (Z x) := by
    rw [hp x, hlimEq x, hB x (mem_univ _)]
  exact ⟨H, contDiff_of_holomorphic_submersion_factor hhol hsur ho p.contMDiff hH, hH⟩

end LeanGeometry.Kahler
