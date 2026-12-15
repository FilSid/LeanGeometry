module

public import LeanGeometry.Ilmanen1995.CenteredShrinkerVariation
import all LeanGeometry.Ilmanen1995.ChartHolderAlgebra
import all LeanGeometry.Ilmanen1995.MixedSurfaceDifferences
import all LeanGeometry.Ilmanen1995.FrozenChartMetric
import all LeanGeometry.Ilmanen1995.DifferentiatedChartHolder
import all LeanGeometry.Ilmanen1995.VectorChartRegularity
import all LeanGeometry.Ilmanen1995.InteriorChartRegularity
import all LeanGeometry.Ilmanen1995.InteriorChartDifferences
import all LeanGeometry.Ilmanen1995.FrozenChartEquation
import all LeanGeometry.Ilmanen1995.FrozenChartVariation
import all LeanGeometry.Ilmanen1995.CenteredChartEquation
import all LeanGeometry.Ilmanen1995.CenteredChartEstimates
import all LeanGeometry.Ilmanen1995.CenteredShrinkerVariation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The two gains from half-Hölder graphs to twice differentiable charts -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff NNReal Topology

namespace SurfaceSchauder

open MeasureTheory
open scoped InnerProductSpace

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {V : Set Plane} {a : ℝ} {u : Plane → ℝ} {G : Plane → E} {n : ℕ}
local notation "Coeffs" => Fin 2 → Fin 2 → ℝ
local notation "Dual" => Plane →L[ℝ] ℝ

variable {F : Plane → Plane →L[ℝ] E} {q : Plane → ℝ} {b : Plane → Plane → ℝ}
    {x p : Plane} {L : Plane →L[ℝ] E}
variable {S U : Set E} {π₀ : E →L[ℝ] Plane}
open Huisken1990

omit [FiniteDimensional ℝ E] in
private theorem position_normal_smooth (hl : Injective L) (y : E) :
    ContDiffAt ℝ ∞ (fun p : (Plane →L[ℝ] E) × E ↦ positionNormal p.1 p.2) (L,y) := by
  have he (i : Fin 2) :
      ContDiffAt ℝ ∞ (fun p : (Plane →L[ℝ] E) × E ↦ p.1 (frame i)) (L,y) :=
    contDiffAt_fst.clm_apply contDiffAt_const
  apply contDiffAt_snd.sub
  apply ContDiffAt.sum
  intro i _
  apply (contDiffAt_snd.inner ℝ (he i)).smul
  unfold dualTangent
  apply ContDiffAt.sum
  intro j _
  exact (((smooth_metric hl).2 i j).comp (L,y) contDiffAt_fst).smul (he j)

omit [FiniteDimensional ℝ E] in
private theorem coeff_smooth {m : ℝ} (hl : Injective L) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (Plane →L[ℝ] E) ↦ coefficients p.1 p.2) (m,L) := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  exact contDiffAt_fst.mul (((smooth_metric hl).2 i j).comp (m,L) contDiffAt_snd)

private theorem LocalHolder.pull_linear {D X : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] {f : X → Y}
    {z : D} (l : D →L[ℝ] X) (hf : LocalHolder f (l z) a) :
    LocalHolder (f ∘ l) z a := by
  obtain ⟨C,U,hU,h⟩ := hf
  have hh := h.comp (holderOnWith_one.mpr (l.lipschitzWith.lipschitzOnWith (s := l ⁻¹' U)))
    (mapsTo_preimage l U)
  rw [mul_one] at hh
  exact ⟨_,_,l.continuous.continuousAt.preimage_mem_nhds hU,hh⟩

omit [FiniteDimensional ℝ E] in
private theorem flux_smooth (hl : Injective L) :
    ContDiffAt ℝ ∞ (fun M ↦ coefficients (areaFactor M) M) L :=
  (coeff_smooth (m := areaFactor L) hl).comp (f := fun M ↦ (areaFactor M,M)) L
    ((smooth_metric hl).1.prodMk contDiffAt_id)

omit [FiniteDimensional ℝ E] in
private theorem source_smooth (π₀ : E →L[ℝ] Plane) (v : E)
    (L₀ L : Plane →L[ℝ] E) (w : E) (hl : Injective L) :
    ContDiffAt ℝ ∞ (fun z : (Plane →L[ℝ] E) × ((Plane →L[ℝ] E) × E) ↦
      let N := positionNormal z.2.1 z.2.2
      areaFactor z.2.1 * ⟪v,N-z.1 (π₀ N)⟫_ℝ / 2) (L₀,L,w) := by
  have hn := (position_normal_smooth hl w).comp (L₀,L,w) contDiffAt_snd
  have ha := (smooth_metric hl).1.comp (L₀,L,w) (contDiffAt_fst.comp _ contDiffAt_snd)
  exact (ha.mul (contDiffAt_const.inner ℝ (hn.sub
    (contDiffAt_fst.clm_apply (π₀.contDiff.contDiffAt.comp _ hn))))).div_const 2

omit [FiniteDimensional ℝ E] in
private theorem source_holder (h : IsProjectedSurfaceChart S U π₀ V G)
    (ha : 0 < a) (ha' : a ≤ 1)
    (hg : HolderOrder V a G 1) (v : E) {y : Plane} (hx : x ∈ V) (hy : y ∈ V) :
    LocalHolder (uncurry (sourceAt π₀ v G)) (x,y) a := by
  have hd := hg.fderiv_order (n := 0) h.2.1 ha ha'
  have hc := hg.lower (n := 0) h.2.1 ha ha'
  rw [HolderOrder] at hd hc
  have h1 := LocalHolder.pull_linear (a := a) (z := (x,y))
    (ContinuousLinearMap.fst ℝ Plane Plane) (f := fderiv ℝ G) (hd _ hx)
  have h2 := LocalHolder.pull_linear (a := a) (z := (x,y))
    (ContinuousLinearMap.snd ℝ Plane Plane) (f := fun z ↦ (fderiv ℝ G z,G z))
      ((hd _ hy).pair (hc _ hy) ha)
  exact (h1.pair h2 ha).comp ha
    ((source_smooth π₀ v (fderiv ℝ G x) (fderiv ℝ G y) (G y)
      (h.regular.2.2 y hy).2.2.1).of_le (by simp))

omit [FiniteDimensional ℝ E] in
private theorem projection_bound (h : IsProjectedSurfaceChart S U π₀ V G) (hx : x ∈ V) :
    Injective (fderiv ℝ G x) ∧ ∀ z, ‖z‖ ≤ (‖π₀‖+1)*‖fderiv ℝ G x z‖ := by
  obtain ⟨_,he,hi,_⟩ := h.regular.2.2 x hx
  refine ⟨hi,fun z ↦ ?_⟩
  have hh : π₀ (fderiv ℝ G x z) = z := DFunLike.congr_fun he z
  exact (congrArg norm hh).ge.trans ((π₀.le_opNorm _).trans (by gcongr; linarith))

omit [FiniteDimensional ℝ E] in
private theorem coord_smooth (h : ContDiffOn ℝ n G V) (v : E) :
    ContDiffOn ℝ n (coordFunction v G) V :=
  contDiffOn_const.inner ℝ h

private theorem graph_frozen
    (h : IsProjectedSurfaceChart S U π₀ V G) (hw : IsWeakShrinkerChartOn V G)
    (ha : 0 < a) (ha' : a ≤ 1) (hg : HolderOrder V a G 1)
    (v : E) {s : ℝ} (hs : s-1 ≤ a+a) (hs' : s-2 ≤ a) (hp : p ∈ V) :
    FrozenNear (coordFunction v G) (fderiv ℝ G) p s := by
  have hD := hg.fderiv_order (n := 0) h.2.1 ha ha'
  have hF (x : Plane) (hx : x ∈ V) : LocalHolder (fderiv ℝ G) x a := by
    rw [HolderOrder] at hD
    exact hD x hx
  have hA (x : Plane) (hx : x ∈ V) : LocalHolder (fluxCoeffs G) x a :=
    (hF _ hx).comp ha ((flux_smooth (h.regular.2.2 x hx).2.2.1).of_le (by simp))
  have hb (x : Plane) (hx : x ∈ V) : ContinuousOn (sourceAt π₀ v G x) V := by
    intro y hy
    have hc := (source_holder h ha ha' hg v hx hy).continuousAt ha
    exact (hc.comp (f := fun z ↦ (x,z))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hq : ContinuousAt (areaFactor ∘ fderiv ℝ G) p :=
    (smooth_metric (h.regular.2.2 _ hp).2.2.1).1.continuousAt.comp
      ((hF _ hp).continuousAt ha)
  have hc : HolderOrder V a (coordFunction v G) 1 :=
    hg.comp (Φ := innerSL ℝ v) h.2.1 ha ha' (fun _ _ ↦ (innerSL ℝ v).contDiff.contDiffAt)
  have hd := hc.fderiv_order (n := 0) h.2.1 ha ha'
  rw [HolderOrder] at hd
  exact (centered_graph_equation h hw v).frozen_near h.2.1 hc.c1
    (LocalHolder.pointwise hA ha) hb hp (areaFactor_pos (h.regular.2.2 _ hp).2.2.1)
    hq ((hF _ hp).continuousAt ha) (show 0 < ‖π₀‖+1 by positivity)
    (fun _ hx ↦ projection_bound h hx) ha ha ha hs hs' (hA p hp) (hd p hp)
    (source_holder h ha ha' hg v hp hp)

private theorem initial_gain
    (h : IsProjectedSurfaceChart S U π₀ V G) (hw : IsWeakShrinkerChartOn V G)
    (hg : HolderOrder V (1/2) G 1) :
    HolderOrder V (3/4) G 1 := by
  refine projected_coordinates h.2.1 (by norm_num) (by norm_num) fun v ↦ ?_
  exact first_gain h.2.1 (coord_smooth (n := 1) (by simpa using h.2.2.2.2) v)
    (by norm_num) (by norm_num) (F := fderiv ℝ G)
    (fun _ hp ↦ graph_frozen h hw (by norm_num) (by norm_num) hg v
      (by norm_num) (by norm_num) hp)

private theorem quadratic_gain
    (h : IsProjectedSurfaceChart S U π₀ V G) (hw : IsWeakShrinkerChartOn V G)
    (hg : HolderOrder V (1/2) G 1) :
    HolderOrder V (1/2) G 2 := by
  have h₁ := initial_gain h hw hg
  refine projected_coordinates h.2.1 (by norm_num) (by norm_num) fun v ↦ ?_
  exact second_gain h.2.1 (coord_smooth (n := 1) (by simpa using h.2.2.2.2) v)
    (by norm_num) (by norm_num) (F := fderiv ℝ G)
    (fun _ hp ↦ graph_frozen h hw (by norm_num) (by norm_num) h₁ v
      (by norm_num) (by norm_num) hp)

omit [FiniteDimensional ℝ E] in
private theorem holder_of_half (h : IsProjectedSurfaceChart S U π₀ V G)
    {K : ℝ} (hK : 0 ≤ K)
    (hh : ∀ x ∈ V, ∀ y ∈ V, ‖fderiv ℝ G y - fderiv ℝ G x‖ ≤ K * Real.sqrt ‖y-x‖) :
    HolderOrder V (1/2) G 1 := by
  refine HolderOrder.mk_succ (n := 0) h.2.1 (by norm_num) (by norm_num) h.2.2.2.2 ?_
  rw [HolderOrder]
  intro p hp
  refine (localHolder_iff (by norm_num)).mpr ⟨K+1,by positivity,?_⟩
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (h.2.1.mem_nhds hp) (h.2.1.mem_nhds hp)] with z hz
  rw [← Real.sqrt_eq_rpow]
  exact (hh z.2 hz.2 z.1 hz.1).trans (by gcongr; linarith)

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
