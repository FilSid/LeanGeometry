module

public import LeanGeometry.Ilmanen1995.RegularRadiusWindows
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Morse.Deformation
import TauCeti.Geometry.Manifold.RegularValue.Level
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.Linarith

/-! # Smooth collars of compact regular bands

A normalized descending flow identifies the whole band with a product based on
its middle level. The inverse flows each point to that level, so the collar
covers all sheets. The empty band is a separate case since a partial
diffeomorphism into a nonempty manifold requires a total inverse function.
-/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IL" => 𝓘(ℝ, Fin 1 → ℝ)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Plane N] [T2Space N]
    [IsManifold IP ∞ N] {f : N → ℝ} {a b s w : ℝ}

private theorem exists_flow_on_regular_band (hf : ContMDiff IP IR ∞ f)
    (hK : IsCompact (f ⁻¹' Icc a b)) (hreg : ∀ x, f x ∈ Icc a b → mvfderiv IP f x ≠ 0) :
    ∃ φ : Flow ℝ N, ContMDiff ((IR).prod IP) IP ∞ (fun p : ℝ × N ↦ φ p.1 p.2) ∧
      ∀ x, f x ∈ Icc a b → ∀ t ∈ Icc a b, f (φ (f x - t) x) = t := by
  obtain ⟨φ, hφ, hanti, hlt, hdown⟩ := TauCeti.exists_flow_apply_eq_sub hf hK
    (fun x hx hy ↦ TauCeti.mvfderiv_eq_zero_iff.not.mp (hreg x ⟨hx, hy⟩))
  refine ⟨φ, hφ, fun x hx t ht ↦ ?_⟩
  rcases le_total t (f x) with h | h
  · rw [hdown x _ (sub_nonneg.mpr h) (by rw [sub_sub_cancel]; exact ht.1) hx.2, sub_sub_cancel]
  have he (y : N) (u : ℝ) (hy : f y = f x) (hu : 0 < u) : f (φ u y) < f x :=
    (hlt y u (hx.1.trans_eq hy.symm) (hy.trans_le hx.2) hu).trans_eq hy
  rw [← neg_sub, φ.apply_neg_eq_add_of_apply_eq_sub hf.continuous
    (fun z ↦ (hanti z).antitoneOn _) (fun z u hu hz hb ↦ hdown z u hu (hx.1.trans hz) hb)
    he rfl (sub_nonneg.mpr h) (by rw [add_sub_cancel]; exact ht.2), add_sub_cancel]

private theorem exists_regular_band_collar (hf : ContMDiff IP IR ∞ f)
    (hK : IsCompact (f ⁻¹' Icc a b)) (hreg : ∀ x, f x ∈ Icc a b → mvfderiv IP f x ≠ 0)
    (hw : 0 < w) (ha : a ≤ s - w) (hb : s + w ≤ b) :
    let B := {x : N // f x = s}
    let A := {z : N | |f z - s| < w}
    A = ∅ ∨ ∃ _ : ChartedSpace (Fin 1 → ℝ) B, CompactSpace B ∧ IsManifold IL ∞ B ∧
      ∃ C : PartialDiffeomorph ((IL).prod IR) IP (B × ℝ) N ∞,
        C.source = univ ×ˢ Ioo (-w) w ∧ C.target = A ∧
        (∀ x : B, C (x, 0) = x.val) ∧
        (∀ x t, |t| < w → f (C (x, t)) = s + t) ∧
        ContMDiff ((IL).prod IR) IP ∞ C ∧
        ∀ J ⊆ Ioo (-w) w, C '' (univ ×ˢ J) = {z | f z - s ∈ J} := by
  classical
  intro B A
  rcases A.eq_empty_or_nonempty with hem | ⟨z, hz⟩
  · exact Or.inl hem
  right
  have hs : s ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hB (x : B) : f x ∈ Icc a b := x.property.symm ▸ hs
  have hA (x : N) (hx : x ∈ A) : f x ∈ Icc a b := by
    obtain ⟨hl, hr⟩ := abs_lt.mp (show |f x - s| < w from hx)
    constructor <;> linarith
  have hv : TauCeti.IsRegularValue IP IR f s := TauCeti.isRegularValue_iff.mpr fun x hx ↦
    TauCeti.isRegularPoint_iff_mvfderiv_ne_zero.mpr (hreg x (hx.symm ▸ hs))
  have hd : Module.finrank ℝ Plane - Module.finrank ℝ ℝ = 1 := by simp [Module.finrank_prod]
  have hfs : ∀ x : N, f x = s → ContMDiffAt IP IR ∞ f x := fun x _ ↦ hf x
  let _ : ChartedSpace (Fin 1 → ℝ) B :=
    TauCeti.regularLevelChartedSpace (fun x hx ↦ (hfs x hx).of_le (by simp)) hv hd
  have hman : IsManifold IL ∞ B := TauCeti.isManifold_regularLevel (by simp) hfs hv hd
  have hcompact : CompactSpace B := isCompact_iff_compactSpace.mp
    (hK.of_isClosed_subset (isClosed_eq hf.continuous continuous_const)
      (fun x hx ↦ hB ⟨x, hx⟩))
  have he := TauCeti.isSmoothEmbedding_coe_regularLevel (by simp) hfs hv hd
  obtain ⟨φ, hφ, ht⟩ := exists_flow_on_regular_band hf hK hreg
  let ψ : B × ℝ → N := fun p ↦ φ (-p.2) p.1.val
  have hψ : ContMDiff ((IL).prod IR) IP ∞ ψ :=
    hφ.comp (contMDiff_snd.neg.prodMk (he.contMDiff.comp contMDiff_fst))
  have hψf (x : B) (t : ℝ) (ht' : |t| < w) : f (ψ (x, t)) = s + t := by
    obtain ⟨hl, hr⟩ := abs_lt.mp ht'
    have hp := ht x (hB x) (s + t) ⟨by linarith, by linarith⟩
    rw [x.property, sub_add_cancel_left] at hp
    exact hp
  let V := (univ : Set B) ×ˢ Ioo (-w) w
  have hmaps : MapsTo ψ V A := by
    rintro ⟨x, t⟩ hx
    have htx := abs_lt.mpr (show t ∈ Ioo (-w) w from hx.2)
    change |f (ψ (x, t)) - s| < w
    rwa [hψf x t htx, add_sub_cancel_left]
  have hopen : IsOpen A := isOpen_lt (hf.continuous.sub continuous_const).abs continuous_const
  have hdown (y : N) (hy : y ∈ A) : f (φ (f y - s) y) = s := ht y (hA y hy) s hs
  let g : N → B := fun y ↦ if hy : y ∈ A then ⟨φ (f y - s) y, hdown y hy⟩
    else ⟨φ (f z - s) z, hdown z hz⟩
  have hg (y : N) (hy : y ∈ A) : (g y).val = φ (f y - s) y := by simp [g, hy]
  have hgs : ContMDiffOn IP IL ∞ g A := by
    intro y hy
    have hc : ContMDiffAt IP IP ∞ (Subtype.val ∘ g) y :=
      (hφ.comp ((hf.sub contMDiff_const).prodMk contMDiff_id) y).congr_of_eventuallyEq
        (by filter_upwards [hopen.mem_nhds hy] with x hx using hg x hx)
    apply ContMDiffAt.contMDiffWithinAt
    rw [ContMDiffAt.iff_comp_isImmersionAt (he.isImmersion.isImmersionAt (g y))]
    exact ⟨he.isEmbedding.continuousAt_iff.mpr hc.continuousAt, hc⟩
  let C : PartialDiffeomorph ((IL).prod IR) IP (B × ℝ) N ∞ := {
    toFun := ψ
    invFun := fun y ↦ (g y, f y - s)
    source := V
    target := A
    map_source' := fun _ hx ↦ hmaps hx
    map_target' := fun _ hy ↦ ⟨mem_univ _, abs_lt.mp hy⟩
    left_inv' := by
      rintro ⟨x, t⟩ hx
      have ht' : |t| < w := abs_lt.mpr hx.2
      have heq : f (ψ (x, t)) - s = t := by rw [hψf x t ht', add_sub_cancel_left]
      refine Prod.ext (Subtype.ext ?_) heq
      change (g (ψ (x, t))).val = x.val
      rw [hg _ (hmaps hx), heq]
      change φ t (φ (-t) x.val) = x.val
      rw [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
    right_inv' := by
      intro y hy
      change φ (-(f y - s)) (g y).val = y
      rw [hg y hy, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
    open_source := isOpen_univ.prod isOpen_Ioo
    open_target := hopen
    contMDiffOn_toFun := hψ.contMDiffOn
    contMDiffOn_invFun := hgs.prodMk (hf.sub contMDiff_const).contMDiffOn }
  refine ⟨inferInstance, hcompact, hman, C, rfl, rfl, ?_, hψf, hψ, ?_⟩
  · intro x
    change φ (-0) x.val = x.val
    rw [neg_zero, Flow.map_zero_apply]
  intro J hJ
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, ⟨_, ht'⟩, rfl⟩
    change f (ψ (x, t)) - s ∈ J
    rwa [hψf x t (abs_lt.mpr (hJ ht')), add_sub_cancel_left]
  · intro hy
    exact ⟨(g y, f y - s), ⟨mem_univ _, hy⟩, C.right_inv (abs_lt.mpr (hJ hy))⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : N → E} {y : E} {u v r : ℝ}

/-- A prescribed strip in squared distance has a global collar over the level
of the central squared radius, unless the entire strip is empty. Every smaller
set of heights gives exactly the corresponding subset of the band. -/
public theorem IsRegularRadiusWindow.exists_band_collar_of_le
    (H : IsRegularRadiusWindow G y a b u v) (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (hu : 0 ≤ u) (hw : 0 < w) (hl : u ^ 2 ≤ r ^ 2 - w) (hr : r ^ 2 + w ≤ v ^ 2) :
    let B := {x : N // dist (G x) y ^ 2 = r ^ 2}
    {z : N | |dist (G z) y ^ 2 - r ^ 2| < w} = ∅ ∨
      ∃ _ : ChartedSpace (Fin 1 → ℝ) B, CompactSpace B ∧ IsManifold IL ∞ B ∧
        ∃ C : PartialDiffeomorph ((IL).prod IR) IP (B × ℝ) N ∞,
          C.source = univ ×ˢ Ioo (-w) w ∧
          C.target = {z | |dist (G z) y ^ 2 - r ^ 2| < w} ∧
          (∀ x : B, C (x, 0) = x.val) ∧
          (∀ x t, |t| < w → dist (G (C (x, t))) y ^ 2 = r ^ 2 + t) ∧
          ContMDiff ((IL).prod IR) IP ∞ C ∧
          ∀ J ⊆ Ioo (-w) w, C '' (univ ×ˢ J) = {z | dist (G z) y ^ 2 - r ^ 2 ∈ J} := by
  let f := fun x ↦ dist (G x) y ^ 2
  have hf : ContMDiff IP IR ∞ f := by
    simp only [f, dist_eq_norm]
    exact ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contMDiff.comp hG
  have he (x : N) : f x ∈ Icc (u ^ 2) (v ^ 2) ↔ dist (G x) y ∈ Icc u v :=
    and_congr (sq_le_sq₀ hu dist_nonneg) (sq_le_sq₀ dist_nonneg (hu.trans H.lt.le))
  have hK : IsCompact (f ⁻¹' Icc (u ^ 2) (v ^ 2)) := by
    rw [show f ⁻¹' Icc (u ^ 2) (v ^ 2) = G ⁻¹' {z | dist z y ∈ Icc u v} from Set.ext he]
    exact H.compact
  exact exists_regular_band_collar hf hK (fun x hx ↦ H.regular _ ((he x).mp hx) x rfl) hw hl hr

/-- Each interior radius of a compact regular window admits a positive collar
width in squared distance, also when the radial level is empty. -/
public theorem IsRegularRadiusWindow.exists_band_collar
    (H : IsRegularRadiusWindow G y a b u v) (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (hu : 0 ≤ u) (hr : r ∈ Ioo u v) :
    ∃ w > 0, u ^ 2 ≤ r ^ 2 - w ∧ r ^ 2 + w ≤ v ^ 2 ∧
      let B := {x : N // dist (G x) y ^ 2 = r ^ 2}
      {z : N | |dist (G z) y ^ 2 - r ^ 2| < w} = ∅ ∨
        ∃ _ : ChartedSpace (Fin 1 → ℝ) B, CompactSpace B ∧ IsManifold IL ∞ B ∧
          ∃ C : PartialDiffeomorph ((IL).prod IR) IP (B × ℝ) N ∞,
            C.source = univ ×ˢ Ioo (-w) w ∧
            C.target = {z | |dist (G z) y ^ 2 - r ^ 2| < w} ∧
            (∀ x : B, C (x, 0) = x.val) ∧
            (∀ x t, |t| < w → dist (G (C (x, t))) y ^ 2 = r ^ 2 + t) ∧
            ContMDiff ((IL).prod IR) IP ∞ C ∧
            ∀ J ⊆ Ioo (-w) w, C '' (univ ×ˢ J) = {z | dist (G z) y ^ 2 - r ^ 2 ∈ J} := by
  have hr₀ := hu.trans hr.1.le
  let w := min (r ^ 2 - u ^ 2) (v ^ 2 - r ^ 2)
  have hw : 0 < w := lt_min (sub_pos.mpr ((sq_lt_sq₀ hu hr₀).mpr hr.1))
    (sub_pos.mpr ((sq_lt_sq₀ hr₀ (hr₀.trans hr.2.le)).mpr hr.2))
  have hl : u ^ 2 ≤ r ^ 2 - w := le_sub_comm.mpr (min_le_left _ _)
  have hu' : r ^ 2 + w ≤ v ^ 2 := le_sub_iff_add_le'.mp (min_le_right _ _)
  exact ⟨w, hw, hl, hu', H.exists_band_collar_of_le hG hu hw hl hu'⟩

end LeanGeometry.Ilmanen1995
