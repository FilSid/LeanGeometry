module

public import LeanGeometry.Ilmanen1995.RegularPolar
public import LeanGeometry.Ilmanen1995.RadialMinimum
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Disk or annulus for a radial function without saddles

This applies to an entire connected component at a prescribed radius. A component
with a positive minimum is capped at that point. The other components retain a
punctured-disk coordinate across the whole range of levels.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Metric Set Topology TauCeti
open scoped ContDiff Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "Disc" => ball (0 : ℂ) 1
local notation "Ann" => ball (0 : ℂ) 1 \ {0}

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X]
    {f : X → ℝ} {a b : ℝ}

private theorem extend_polar_coordinate {x : X}
    (e : ↥({x}ᶜ : Set X) ≃ₜ ↥(Ann))
    (hρ : Continuous f) (h0 : f x = 0) (h : ∀ y, ‖(e y : ℂ)‖ = f y.val) :
    ∃ F : X ≃ₜ ↥(Disc), F x = ⟨0, mem_ball_self zero_lt_one⟩ ∧
      ∀ y, ‖(F y : ℂ)‖ = f y := by
  classical
  let g (y : X) : ℂ := if hy : y ∈ ({x}ᶜ : Set X) then e ⟨y, hy⟩ else 0
  have gx : g x = 0 := dite_eq_right (by simp)
  have ge (z : ↥({x}ᶜ : Set X)) : g z.val = (e z : ℂ) := dite_eq_left z.property
  have gn (y : X) : ‖g y‖ = f y := by
    by_cases hxy : y = x
    · rw [hxy, gx, h0, norm_zero]
    rw [ge ⟨y, hxy⟩, h]
  have gc : Continuous g := by
    have go : ContinuousOn g {x}ᶜ := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp e.continuous).congr (fun z ↦ (ge z).symm)
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hxy : y = x
    · subst y
      rw [ContinuousAt, gx, tendsto_zero_iff_norm_tendsto_zero, funext gn, ← h0]
      exact hρ.continuousAt
    exact go.continuousAt (isOpen_compl_singleton.mem_nhds hxy)
  have gne (y) (hy : y ≠ x) : g y ≠ 0 := by
    rw [ge ⟨y, hy⟩]
    exact (e ⟨y, hy⟩).property.2
  have gi : Injective g := by
    intro y z he
    by_cases hy : y = x
    · rw [hy, gx] at he
      exact hy.trans (by_contra fun hz : x ≠ z ↦ gne z (Ne.symm hz) he.symm)
    have hz : z ≠ x := fun h ↦ gne y hy (he.trans ((congrArg g h).trans gx))
    rw [ge ⟨y, hy⟩, ge ⟨z, hz⟩] at he
    exact congrArg Subtype.val (e.injective (Subtype.ext he))
  have gr : range g = Disc := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      by_cases hy : y = x
      · rw [hy, gx]
        exact mem_ball_self zero_lt_one
      rw [ge ⟨y, hy⟩]
      exact (e ⟨y, hy⟩).property.1
    · intro hz
      by_cases hzero : z = 0
      · exact ⟨x, gx.trans hzero.symm⟩
      obtain ⟨y, hy⟩ := e.surjective ⟨z, hz, hzero⟩
      exact ⟨y.val, (ge y).trans (congrArg Subtype.val hy)⟩
  have hd : Module.finrank ℝ Plane = Module.finrank ℝ ℂ := by
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  let F := (gc.isOpenEmbedding_of_injective gi hd).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr gr)
  exact ⟨F, Subtype.ext gx, gn⟩

variable [IsManifold IP ∞ X]

omit [T2Space X] [IsManifold IP ∞ X] in
/-- Restricting to an open submanifold preserves scalar critical points. -/
public theorem mvfderiv_comp_open_inclusion_eq_zero_iff
    (hf : ContMDiff IP IR ∞ f) (U : TopologicalSpace.Opens X) (x : U) :
    mvfderiv IP (fun y : U ↦ f y.val) x = 0 ↔ mvfderiv IP f x.val = 0 := by
  rw [TauCeti.mvfderiv_eq_zero_iff, TauCeti.mvfderiv_eq_zero_iff]
  have hval := (contMDiff_subtype_val (I := IP) (U := U) (n := ∞) x).mdifferentiableAt (by simp)
  change mfderiv IP IR (f ∘ (Subtype.val : U → X)) x = 0 ↔ _
  rw [mfderiv_comp x (hf.mdifferentiableAt (by simp)) hval]
  have hs := ((TauCeti.isLocalDiffeomorph_subtype_val (I := IP) (n := ∞)
    (U := U) x).isInvertible_mfderiv (by simp)).surjective
  constructor
  · intro h
    ext v
    obtain ⟨u, rfl⟩ := hs v
    exact DFunLike.congr_fun h u
  · intro h
    rw [h]
    rfl

variable [SecondCountableTopology X] [ConnectedSpace X]

/-- The topological disk-or-annulus dichotomy, with a formula for all levels
and the unique centre in the disk case. -/
public theorem radial_disk_or_annulus (hf : ContMDiff IP IR ∞ f)
    (hr : ∀ x, f x ∈ Ioo a b)
    (hc : ∀ c d : ℝ, a < c → d < b → IsCompact (f ⁻¹' Icc c d))
    (hmin : ∀ z, mvfderiv IP f z = 0 → ∀ᶠ w in 𝓝 z, f w ≤ f z → w = z) :
    (∃ x, mvfderiv IP f x = 0 ∧ (∀ y, y ≠ x → f x < f y) ∧
      ∃ e : X ≃ₜ ↥(Disc), (e x : ℂ) = 0 ∧ ∀ y, ‖(e y : ℂ)‖ = (f y - f x) / (b - f x)) ∨
    ((∀ x, mvfderiv IP f x ≠ 0) ∧
      ∃ e : X ≃ₜ ↥(Ann), ∀ y, ‖(e y : ℂ)‖ = (f y - a) / (b - a)) := by
  by_cases h : ∀ x, mvfderiv IP f x ≠ 0
  · exact Or.inr ⟨h, exists_regular_polar_homeomorph hf h hr hc⟩
  push Not at h
  obtain ⟨x, hx⟩ := h
  have hlt := strict_global_minimum_of_critical hf hr hc hmin hx
  refine Or.inl ⟨x, hx, hlt, ?_⟩
  let U : TopologicalSpace.Opens X := ⟨{x}ᶜ, isOpen_compl_singleton⟩
  have hdim : 1 < Module.rank ℝ Plane := Module.one_lt_rank_of_one_lt_finrank
    (by simp [Module.finrank_prod])
  let _ : ConnectedSpace U := isConnected_iff_connectedSpace.mp
    (TauCeti.isPathConnected_compl_of_finite_of_one_lt_rank hdim (finite_singleton x)).isConnected
  let g : U → ℝ := fun y ↦ f y.val
  have hg : ContMDiff IP IR ∞ g := hf.comp contMDiff_subtype_val
  have hgr (y : U) : mvfderiv IP g y ≠ 0 := by
    intro hy
    have hy' := (mvfderiv_comp_open_inclusion_eq_zero_iff hf U y).mp hy
    exact (hlt y.val y.property).not_ge
      (strict_global_minimum_of_critical hf hr hc hmin hy' x (Ne.symm y.property)).le
  have hgi (y : U) : g y ∈ Ioo (f x) b := ⟨hlt y.val y.property, (hr y.val).2⟩
  have hgc (c d : ℝ) (hcx : f x < c) (hdb : d < b) : IsCompact (g ⁻¹' Icc c d) := by
    refine IsInducing.subtypeVal.isCompact_iff.mpr ?_
    change IsCompact (Subtype.val '' ((Subtype.val : U → X) ⁻¹' (f ⁻¹' Icc c d)))
    have hrange : f ⁻¹' Icc c d ⊆ range (Subtype.val : U → X) := by
      intro z hz
      have hz' : z ≠ x := by
        rintro rfl
        exact hcx.not_ge hz.1
      exact ⟨⟨z, hz'⟩, rfl⟩
    rw [image_preimage_eq_of_subset hrange]
    exact hc c d ((hr x).1.trans hcx) hdb
  obtain ⟨e, he⟩ := exists_regular_polar_homeomorph hg hgr hgi hgc
  obtain ⟨F, hF, hnorm⟩ := extend_polar_coordinate (x := x) e
    (f := fun y ↦ (f y - f x) / (b - f x))
    ((hf.continuous.sub continuous_const).div_const _) (by simp) he
  exact ⟨F, congrArg Subtype.val hF, hnorm⟩

end LeanGeometry.Ilmanen1995
