module

public import LeanGeometry.Ilmanen1995.LevelTransport
public import Mathlib.Analysis.Complex.Basic
import LeanGeometry.Ilmanen1995.SmoothOneManifoldCircles
import TauCeti.Geometry.Manifold.RegularValue.Level
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Regular polar coordinates on an open surface band -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Metric Set Topology TauCeti
open scoped ContDiff Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "IL" => 𝓘(ℝ, Fin 1 → ℝ)

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X]
    [IsManifold IP ∞ X] {f : X → ℝ} {a b : ℝ}

private theorem regular_circle {a : ℝ} [ConnectedSpace {x // f x = a}]
    (hf : ContMDiff IP IR ∞ f) (hreg : ∀ x, mvfderiv IP f x ≠ 0)
    (hK : IsCompact {y | f y = a}) :
    Nonempty ({x // f x = a} ≃ₜ Circle) := by
  have hv : TauCeti.IsRegularValue IP IR f a :=
    TauCeti.isRegularValue_iff.mpr fun x _ ↦
      TauCeti.isRegularPoint_iff_mvfderiv_ne_zero.mpr (hreg x)
  have hd : Module.finrank ℝ Plane - Module.finrank ℝ ℝ = 1 := by simp [Module.finrank_prod]
  have hs : ∀ x : X, f x = a → ContMDiffAt IP IR ∞ f x := fun x _ ↦ hf x
  let L := {x : X // f x = a}
  let _ : ChartedSpace (Fin 1 → ℝ) L :=
    TauCeti.regularLevelChartedSpace (fun x hx ↦ (hs x hx).of_le (by simp)) hv hd
  have : IsManifold IL ∞ L := TauCeti.isManifold_regularLevel (by simp) hs hv hd
  have : CompactSpace L := isCompact_iff_compactSpace.mp hK
  obtain ⟨_, γ, hγ⟩ := exists_smooth_periodic_immersions_of_compact_1d (L₀ := L)
  obtain ⟨z⟩ := (inferInstance : Nonempty L)
  let c : ConnectedComponents L := ConnectedComponents.mk z
  obtain ⟨hsm, hp, _, hi, hs'⟩ := hγ c
  let _ : Fact (0 < 2 * Real.pi) := ⟨mul_pos zero_lt_two Real.pi_pos⟩
  let g : AddCircle (2 * Real.pi) → L := hp.lift
  have hg : Continuous g := continuous_quot_lift _ hsm.continuous
  have hgi : Injective g := by
    intro x y h
    obtain ⟨s, hs, rfl⟩ := AddCircle.eq_coe_Ioc x
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ioc y
    exact congrArg (fun u : ℝ ↦ (u : AddCircle (2 * Real.pi))) (hi hs ht h)
  have hgs : Surjective g := by
    intro x
    have hx : x ∈ γ c '' Ioc 0 (2 * Real.pi) := by
      rw [hs']
      exact Subsingleton.elim _ _
    obtain ⟨t, _, rfl⟩ := hx
    exact ⟨(t : AddCircle (2 * Real.pi)), rfl⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hgi, hgs⟩) hg
  exact ⟨e.symm.trans AddCircle.homeomorphCircle'⟩

variable [SecondCountableTopology X] [ConnectedSpace X]

/-- A connected regular band with compact interior strips is an annulus.
The radius is the normalized level, including its precise lower endpoint. -/
public theorem exists_regular_polar_homeomorph
    (hf : ContMDiff IP IR ∞ f) (hreg : ∀ x, mvfderiv IP f x ≠ 0)
    (hr : ∀ x, f x ∈ Ioo a b)
    (hc : ∀ c d : ℝ, a < c → d < b → IsCompact (f ⁻¹' Icc c d)) :
    ∃ e : X ≃ₜ ↥(ball (0 : ℂ) 1 \ {0}), ∀ x, ‖(e x : ℂ)‖ = (f x - a) / (b - a) := by
  obtain ⟨T, hT, hl, hid, ht⟩ := exists_smooth_level_transport hf hreg hr hc
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let s := f x₀
  have hs : s ∈ Ioo a b := hr x₀
  have hab := hs.1.trans hs.2
  have hba := sub_pos.mpr hab
  let r (x : X) := T (s, x)
  have hrc : Continuous r := hT.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) (fun x ↦ ⟨hs, mem_univ _⟩)
  let L := {x : X // f x = s}
  let R : X → L := fun x ↦ ⟨r x, hl s hs x⟩
  have hR : Continuous R := hrc.subtype_mk _
  have hRs : Surjective R := fun x ↦ ⟨x.val, Subtype.ext (by
    change T (s, x.val) = x.val
    exact (congrArg (fun t ↦ T (t, x.val)) x.property.symm).trans (hid _))⟩
  let _ : ConnectedSpace L := hRs.connectedSpace hR
  have hK : IsCompact {x | f x = s} := by
    simpa [Icc_self, preimage, mem_singleton_iff] using hc s s hs.1 hs.2
  obtain ⟨e⟩ := regular_circle hf hreg hK
  let ρ (x : X) := (f x - a) / (b - a)
  have hpos (x) : 0 < ρ x := div_pos (sub_pos.mpr (hr x).1) hba
  have hlt (x) : ρ x < 1 := (div_lt_one hba).mpr (sub_lt_sub_right (hr x).2 a)
  let F (x : X) := ρ x • (e (R x) : ℂ)
  have hnorm (x : X) : ‖F x‖ = ρ x := by
    rw [show F x = ρ x • (e (R x) : ℂ) from rfl, norm_smul, Circle.norm_coe, mul_one,
      Real.norm_eq_abs, abs_of_pos (hpos x)]
  have hFc : Continuous F := ((hf.continuous.sub continuous_const).div_const _).smul
    (continuous_subtype_val.comp (e.continuous.comp hR))
  have hFi : Injective F := by
    intro x y hxy
    have he : ρ x = ρ y := (hnorm x).symm.trans ((congrArg norm hxy).trans (hnorm y))
    have he' : f x = f y := sub_left_inj.mp ((div_left_inj₀ hba.ne').mp he)
    have he'' : R x = R y := by
      apply e.injective
      apply Subtype.ext
      apply smul_right_injective _ (hpos x).ne'
      exact hxy.trans (congrArg (fun v : ℝ ↦ v • (e (R y) : ℂ)) he.symm)
    have h := congrArg (fun z : L ↦ T (f y, z.val)) he''
    change T (f y, T (s, x)) = T (f y, T (s, y)) at h
    rw [ht _ (hr y) _ hs, ht _ (hr y) _ hs, hid y, ← he', hid x] at h
    exact h
  have him : range F = ball (0 : ℂ) 1 \ {0} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨mem_ball_zero_iff.mpr ((hnorm x).trans_lt (hlt x)),
        norm_pos_iff.mp ((hnorm x).symm ▸ hpos x)⟩
    · rintro ⟨hz, hn⟩
      have hlt' := mem_ball_zero_iff.mp hz
      have hpos' : 0 < ‖z‖ := norm_pos_iff.mpr hn
      let u : Circle := ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos'), inv_mul_cancel₀ hpos'.ne'])⟩
      let t := a + ‖z‖ * (b - a)
      have ht' : t ∈ Ioo a b := ⟨lt_add_of_pos_right _ (mul_pos hpos' hba), by
        unfold t
        linarith [mul_lt_mul_of_pos_right hlt' hba]⟩
      let y := e.symm u
      let x := T (t, y.val)
      have hρ : ρ x = ‖z‖ := by
        unfold ρ x
        rw [hl t ht']
        exact (div_eq_iff hba.ne').mpr (by unfold t; ring)
      have hR' : R x = y := by
        apply Subtype.ext
        change T (s, T (t, y.val)) = y.val
        rw [ht _ hs _ ht']
        exact (congrArg (fun s ↦ T (s, y.val)) y.property.symm).trans (hid _)
      refine ⟨x, ?_⟩
      unfold F
      rw [hρ, hR', show e y = u from e.apply_symm_apply _]
      exact smul_inv_smul₀ hpos'.ne' z
  have hd : Module.finrank ℝ Plane = Module.finrank ℝ ℂ := by
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  let e' := (hFc.isOpenEmbedding_of_injective hFi hd).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr him)
  exact ⟨e', hnorm⟩

end LeanGeometry.Ilmanen1995
