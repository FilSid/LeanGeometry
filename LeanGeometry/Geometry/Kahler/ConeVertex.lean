module

public import LeanGeometry.Geometry.Kahler.ConeFlow
public import LeanGeometry.Geometry.Kahler.ConeContraction
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.DenseEmbedding
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! # The radial coordinate on the entire punctured affine space

Extend the regular identity using density. Properness and contraction
exclude additional zeros, including zeros on a positive-dimensional
singular set. The resulting product is a homeomorphism of the underlying
spaces. The metric pairing is only asserted on the regular locus.
-/

public section
namespace Flow

open Real Set Filter Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  {d : ℕ} {q : Y → Fin d → ℂ} {o : Y} {β : Fin d → ℝ}

/-- Homogeneity on a dense invariant locus uniquely normalizes the
continuous ambient potential. The positive locus is exactly Y ∖ {o}. -/
theorem extend_homogeneous_potential (Ψ : Flow ℝ Y) (Φ : Flow ℝ X)
    {j : X → Y} (hd : DenseRange j) (he : ∀ t x, j (Φ t x) = Ψ t (j x))
    (hq : IsEmbedding q) (ho : q o = 0) (hβ : ∀ k, 0 < β k)
    (hscale : ∀ y t k, q (Ψ t y) k = (exp (β k * t) : ℂ) * q y k)
    {F : Y → ℝ} (hF : IsProperMap F) (hlow : ∃ a, ∀ y, a ≤ F y)
    (c : ℝ) (hg : ∀ x t, c + F (j (Φ t x)) = exp (2 * t) * (c + F (j x))) :
    let G := fun y ↦ c + F y
    G o = 0 ∧ (∀ y, 0 < G y ↔ y ≠ o) ∧
      (∀ y t, G (Ψ t y) = exp (2 * t) * G y) := by
  intro G
  have hc : Continuous G := continuous_const.add hF.continuous
  have hs (y : Y) (t : ℝ) : G (Ψ t y) = exp (2 * t) * G y := by
    refine congrFun (hd.equalizer (hc.comp (Ψ.continuous (continuous_const (y := t)) continuous_id))
      ((continuous_const (y := exp (2 * t))).mul hc) ?_) y
    funext x
    change c + F (Ψ t (j x)) = exp (2 * t) * (c + F (j x))
    rw [← he, hg]
  have hfix := (Ψ.stationary_iff_vertex hq.isInducing ho hβ hscale hq.injective
    Function.injective_id o).mpr rfl
  have hzero : G o = 0 := by
    have h := hs o 1
    rw [hfix] at h
    have hne : exp (2 * 1) ≠ 1 := (Real.one_lt_exp_iff.mpr (by norm_num)).ne'
    have hmul : (exp (2 * 1) - 1) * G o = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
  refine ⟨hzero, fun y ↦ ⟨fun hy h ↦ (ne_of_gt hy) (h ▸ hzero), ?_⟩, hs⟩
  intro hy
  by_contra! hle
  obtain ⟨a,ha⟩ := hlow
  have hk := hF.isCompact_preimage (isCompact_Icc (a := a) (b := -c))
  classical
  let p (z : Y) : ℝ := if z = y then 1 else 0
  have hb : ∀ᶠ z in 𝓝 o, ∀ x, id x = z → p x ∈ Icc 0 0 := by
    filter_upwards [isClosed_singleton.isOpen_compl.eventually_mem
      (show o ∈ ({y} : Set Y)ᶜ from Ne.symm hy)] with z hz
    rintro x rfl
    simp [p, show x ≠ y from hz]
  obtain ⟨t,ht⟩ := (Ψ.bounds_on_compact_of_homogeneous hq.isInducing ho hβ hscale hb hk).exists
  have hk' : id (Ψ (-t) y) ∈ F ⁻¹' Icc a (-c) := by
    have hd' := (hs y (-t)).trans_le (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hle)
    exact ⟨ha _,by change F (Ψ (-t) y) ≤ -c; unfold G at hd'; linarith only [hd']⟩
  have ht' := ht _ hk'
  rw [← Ψ.map_add, add_neg_cancel, Ψ.map_zero_apply] at ht'
  simp [p] at ht'

omit [T2Space Y] in
/-- The unit level and punctured product include every nonzero singular point. -/
theorem punctured_homeomorph (Ψ : Flow ℝ Y) {G : Y → ℝ} (hc : Continuous G)
    (hp : ∀ y, 0 < G y ↔ y ≠ o) (hs : ∀ y t, G (Ψ t y) = exp (2 * t) * G y) :
    let P := {y : Y // y ≠ o}
    ∃ e : (Ioi (0 : ℝ) × {y : P // √(2 * G y.val) = 1}) ≃ₜ P,
      (∀ r p, (e (r,p)).val = Ψ (log r.val) p.val.val) ∧
      (∀ x, (e.symm x).1.val = √(2 * G x.val)) ∧
      (∀ x, (e.symm x).2.val.val = Ψ (-log (√(2 * G x.val))) x.val) := by
  intro P
  have hi : IsInvariant Ψ {y | y ≠ o} := by
    intro t y hy
    apply (hp _).mp
    rw [hs]
    exact mul_pos (exp_pos _) ((hp _).mpr hy)
  have hd (y : Y) (t : ℝ) : HasDerivAt (fun s ↦ G (Ψ s y)) (2 * G (Ψ t y)) t := by
    simp only [hs]
    convert (((hasDerivAt_id' t).const_mul (2 : ℝ)).exp.mul_const (G y)) using 1
    ring
  obtain ⟨e,h₁,h₂,h₃⟩ := (Ψ.restrict hi).exists_radial_homeomorph
    (f := fun y : P ↦ G y.val) (hc.comp continuous_subtype_val)
    (fun y ↦ (hp _).mpr y.property) (fun y t ↦ hd y.val t)
  exact ⟨e,fun r p ↦ congrArg Subtype.val (h₁ r p),h₂,fun x ↦ congrArg Subtype.val (h₃ x)⟩

end Flow
