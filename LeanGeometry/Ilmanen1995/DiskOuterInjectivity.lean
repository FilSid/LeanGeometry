module

public import LeanGeometry.Ilmanen1995.PolarLevelWinding
public import LeanGeometry.Ilmanen1995.SimpleSliceGap
import TauCeti.Geometry.Manifold.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Propagation of injectivity beyond the central disk

Ilmanen (1995), Lemma 12. At the interface with the central disk, winding
is one by injectivity of the projection. The angular length varies
continuously in the global polar chart and cannot cross `3πs`.
-/

namespace LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas

open Function Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "basis" => Module.Basis.finTwoProd ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E) {q : E} {R a : ℝ}

private theorem punctured_open_connected {V : Set A.manifold} (ho : IsOpen V)
    (hconn : IsConnected V) {z : A.manifold} (hz : z ∈ V) : IsConnected (V \ {z}) := by
  let U : Opens A.manifold := ⟨V,ho⟩
  let x : U := ⟨z,hz⟩
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp hconn
  have hdim : 1 < Module.rank ℝ Plane := Module.one_lt_rank_of_one_lt_finrank
    (by simp [Module.finrank_prod])
  have hp := (TauCeti.isPathConnected_compl_of_finite_of_one_lt_rank hdim
    (finite_singleton x)).isConnected
  have he : (Subtype.val : U → A.manifold) '' {x}ᶜ = V \ {z} := by
    ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.2,fun h ↦ hu (Subtype.ext h)⟩
    · rintro ⟨hy,hne⟩
      exact ⟨⟨y,hy⟩, fun h ↦ hne (congrArg Subtype.val h),rfl⟩
  rw [← he]
  exact hp.image _ continuous_subtype_val.continuousOn

/-- Injectivity of the immersion on a disk follows from the inner
projection property and the curvature and height bounds. -/
public theorem injOn_of_disk_core {V : Set A.manifold} {z : A.manifold}
    (ho : IsOpen V) (hconn : IsConnected V) (hz : z ∈ V)
    (ha : 0 < a) (hzr : ‖A.immersion z - q‖ = a)
    (hr : ∀ x ∈ V, ‖A.immersion x - q‖ < R)
    (hmin : ∀ x ∈ V, x ≠ z → a < ‖A.immersion x - q‖)
    (hc : ∀ c d : ℝ, a < c → d < R →
      IsCompact {x ∈ V | ‖A.immersion x - q‖ ∈ Icc c d})
    (hn : ∀ x ∈ V, A.annularNormalHeight q x ≤ a + (‖A.immersion x - q‖ - a) / 32)
    (hcurv : ∀ x ∈ V, let i := A.chosenIdx x
      Real.sqrt (chartSecondFundamentalSq (A.G i) basis (A.sheetChart i x)) *
        ‖A.immersion x - q‖ ≤ 1/1000000)
    (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ)
    (hj : InjOn (P.starProjection ∘ A.immersion) {x ∈ V | ‖A.immersion x - q‖ ≤ 32*a})
    (ht : ∀ x ∈ V, ‖A.immersion x - q‖ ≤ 32*a →
      ‖Pᗮ.starProjection - (TauCeti.normalSubspace IP A.immersion x).starProjection‖ ≤ 1/100) :
    InjOn A.immersion V := by
  let U : Opens A.manifold := ⟨V \ {z},ho.sdiff isClosed_singleton⟩
  have hU (x : U) : ‖A.immersion x - q‖ ∈ Ioo a R :=
    ⟨hmin _ x.2.1 x.2.2,hr _ x.2.1⟩
  have hcompact (c d : ℝ) (hc' : a < c) (hd : d < R) :
      IsCompact {x : U | ‖A.immersion x - q‖ ∈ Icc c d} := by
    refine IsInducing.subtypeVal.isCompact_iff.mpr ?_
    have he : (Subtype.val : U → A.manifold) '' {x : U | ‖A.immersion x - q‖ ∈ Icc c d} =
        {x ∈ V | ‖A.immersion x - q‖ ∈ Icc c d} := by
      ext x
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact ⟨u.2.1,hu⟩
      · rintro ⟨hx,hxd⟩
        refine ⟨⟨x,hx,fun h ↦ ?_⟩,hxd,rfl⟩
        exact (hc'.trans_le hxd.1).ne ((congrArg (fun y ↦ ‖A.immersion y - q‖)
          (show x = z from h)).trans hzr).symm
    exact (congrArg IsCompact he).mpr (hc _ _ hc' hd)
  have hn' (x : U) : A.annularNormalHeight q x < ‖A.immersion x - q‖ :=
    (hn _ x.2.1).trans_lt (by linarith only [(hU x).1])
  obtain ⟨g,hg,hi,hlev,hper,hbij⟩ := A.exists_polar_coordinates U
    (A.punctured_open_connected ho hconn hz) hU hcompact hn'
  let Γ (s t : ℝ) := (g (s,t) : A.manifold)
  let G : Plane → E := A.immersion ∘ Subtype.val ∘ g
  let L (s : ℝ) := ∫ t in (0:ℝ)..(2*Real.pi), ‖deriv (A.immersion ∘ Γ s) t‖
  have hG : ContDiffOn ℝ 1 G (Ioo a R ×ˢ univ) :=
    (contMDiffOn_iff_contDiffOn.mp (A.contMDiff_immersion.comp_contMDiffOn hg)).of_le (by simp)
  have hL : ContinuousOn L (Ioo a R) := continuousOn_iff_continuous_domRestrict.mpr
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s : Ioo a R ↦ fun t ↦ ‖deriv (A.immersion ∘ Γ s) t‖)
      (continuous_angular_speed hG) 0 (2 * Real.pi))
  have hgap (s : ℝ) (hs : s ∈ Ico (32*a) R)
      (hstart : s = 32*a ∨ L s ≤ 3*Real.pi*s) :
      InjOn A.immersion ((U : Set A.manifold) ∩ A.immersion ⁻¹' sphere q s) ∧
        L s < 3*Real.pi*s := by
    have hs' : s ∈ Ioo a R := ⟨by linarith [hs.1],hs.2⟩
    obtain ⟨hγ,hp,hγi,hb,hγr⟩ := A.regular_of_polar_coordinates hg hi hlev hper hbij hs'
    have hx (t) : Γ s t ∈ V := (g (s,t)).property.1
    have hheight (t) : A.annularNormalHeight q (Γ s t) ≤ 1/16 * s := by
      have hh := hn _ (hx t)
      rw [show ‖A.immersion (Γ s t) - q‖ = s from hγr t] at hh
      linarith only [hh,ha,hs.1]
    have hcur (t) : let i := A.chosenIdx (Γ s t)
        Real.sqrt (chartSecondFundamentalSq (A.G i) basis (A.sheetChart i (Γ s t))) * s ≤
          1/1000000 := by
      have hh := hcurv _ (hx t)
      rwa [show ‖A.immersion (Γ s t) - q‖ = s from hγr t] at hh
    have hh := A.short_slice_gap hγ hp hγi hb (ha.trans hs'.1) hγr hheight hcur (by
      refine hstart.imp_left fun he ↦ ⟨P,⟨e⟩,hj.mono ?_,?_⟩
      · intro y hy
        refine ⟨hy.1.1,?_⟩
        rw [← dist_eq_norm,mem_sphere.mp hy.2,he]
      · intro t
        exact (ht _ (hx t) ((hγr t).trans he).le).trans (by norm_num))
    exact ⟨hh.1,hh.2.1⟩
  intro x hx y hy heq
  let s := ‖A.immersion x - q‖
  have hy' : ‖A.immersion y - q‖ = s := by unfold s; rw [heq]
  rcases le_or_gt s (32*a) with hs | hs
  · exact hj ⟨hx,hs⟩ ⟨hy,hy'.trans_le hs⟩ (congrArg P.starProjection heq)
  have hsR : s < R := hr _ hx
  have hsub : Icc (32*a) s ⊆ Ioo a R := fun _ hu ↦
    ⟨lt_of_lt_of_le (by linarith only [ha]) hu.1,hu.2.trans_lt hsR⟩
  have hshort : L s ≤ 3*Real.pi*s := by
    by_contra! ht'
    have h0 := (hgap (32*a) ⟨le_rfl,hs.trans hsR⟩ (Or.inl rfl)).2
    obtain ⟨u,hu,he⟩ := isPreconnected_Icc.intermediate_value₂ (left_mem_Icc.mpr hs.le)
      (right_mem_Icc.mpr hs.le) (hL.mono hsub)
      (continuous_const.mul continuous_id).continuousOn h0.le ht'.le
    exact (hgap u ⟨hu.1,hu.2.trans_lt hsR⟩ (Or.inr he.le)).2.ne he
  have hmem (w) (hw : w ∈ V) (he : ‖A.immersion w - q‖ = s) :
      w ∈ (U : Set A.manifold) ∩ A.immersion ⁻¹' sphere q s := by
    refine ⟨⟨hw,?_⟩, mem_sphere.mpr ((dist_eq_norm _ _).trans he)⟩
    rintro (rfl : w = z)
    linarith only [hzr,he,ha,hs]
  exact (hgap s ⟨hs.le,hsR⟩ (Or.inr hshort)).1 (hmem x hx rfl) (hmem y hy hy') heq

end LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas
