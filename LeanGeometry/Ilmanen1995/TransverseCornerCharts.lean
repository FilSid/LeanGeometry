module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rectangular coordinates at an actual crossing

Two independent scalar differentials give a chart in which the two
level curves are coordinate axes. In a finite arrangement the other
closed traces can be excluded from a neighborhood of the crossing.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff InnerProductSpace Topology

local notation "Plane" => ℝ × ℝ

/-- A tangent annihilated by a nonzero first covector and tested
nontrivially by a second gives an independent pair of covectors. -/
public theorem linearIndependent_pair_of_covector_transverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E →L[ℝ] ℝ} (ha : a ≠ 0) {v : E} (hva : a v = 0) (hvb : b v ≠ 0) :
    LinearIndependent ℝ ![a,b] := by
  apply (LinearIndependent.pair_iff' ha).mpr
  intro r heq
  apply hvb
  rw [← heq, smul_apply, hva, smul_zero]

/-- A regular level annihilates the velocity of its parametrizing
curve. If the other scalar changes along that velocity, the two
actual scalar derivatives are independent. -/
public theorem linearIndependent_fderiv_pair_of_level_curve
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} {γ : ℝ → E} {t : ℝ} (hx : γ t = x)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hγ : DifferentiableAt ℝ γ t)
    (hlevel : (f ∘ γ) =ᶠ[𝓝 t] fun _ ↦ f x)
    (hregular : fderiv ℝ f x ≠ 0) (htrans : deriv (g ∘ γ) t ≠ 0) :
    LinearIndependent ℝ ![fderiv ℝ f x,fderiv ℝ g x] := by
  have hfComp := (hx.symm ▸ hf).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  have hgComp := (hx.symm ▸ hg).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  apply linearIndependent_pair_of_covector_transverse hregular (v := deriv γ t)
  · rw [← hx, ← hfComp.deriv, hlevel.deriv_eq, deriv_const]
  · rwa [← hx, ← hgComp.deriv]

/-- The transverse radial derivative in a chart-circle arrangement
makes its squared distance differential independent of the defining
function of the curve it crosses. -/
public theorem linearIndependent_fderiv_norm_sq_of_transverse_level_curve
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {x c : E} {γ : ℝ → E} {t : ℝ} (hx : γ t = x)
    (hf : DifferentiableAt ℝ f x) (hγ : DifferentiableAt ℝ γ t)
    (hlevel : (f ∘ γ) =ᶠ[𝓝 t] fun _ ↦ f x)
    (hregular : fderiv ℝ f x ≠ 0) (htrans : ⟪γ t - c, deriv γ t⟫_ℝ ≠ 0) :
    LinearIndependent ℝ ![fderiv ℝ f x,fderiv ℝ (fun z ↦ ‖z - c‖ ^ 2) x] := by
  let g (z : E) := ‖z - c‖ ^ 2
  have hg : DifferentiableAt ℝ g x :=
    ((hasFDerivAt_id x).sub_const c).norm_sq.differentiableAt
  have hder : HasDerivAt (g ∘ γ) (2 * ⟪γ t - c,deriv γ t⟫_ℝ) t :=
    (hγ.hasDerivAt.sub_const c).norm_sq
  apply linearIndependent_fderiv_pair_of_level_curve hx hf hg hγ hlevel hregular
  rw [hder.deriv]
  exact mul_ne_zero two_ne_zero htrans

private theorem invertible_prod_of_linearIndependent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2)
    {a b : E →L[ℝ] ℝ} (h : LinearIndependent ℝ ![a,b]) :
    (a.prod b).IsInvertible := by
  have ha : a ≠ 0 := by simpa only [Matrix.cons_val_zero] using h.ne_zero (0 : Fin 2)
  obtain ⟨u,hu⟩ : ∃ u, a u ≠ 0 := by
    by_contra! hn
    exact ha (ContinuousLinearMap.ext hn)
  obtain ⟨v,hva,hvb⟩ : ∃ v : E, a v = 0 ∧ b v ≠ 0 := by
    by_contra! hn
    apply (LinearIndependent.pair_iff' ha).mp h (b u / a u)
    apply ContinuousLinearMap.ext
    intro x
    let y := x - (a x / a u) • u
    have hay : a y = 0 := by simp [y, div_mul_cancel₀ _ hu]
    have hby := hn y hay
    simp only [y,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hby
    rw [smul_apply,smul_eq_mul,hby]
    ring
  let L := a.prod b
  have hs : Surjective L := by
    rintro ⟨s,t⟩
    let w := (s / a u) • u
    let z := w + ((t - b w) / b v) • v
    refine ⟨z,Prod.ext ?_ ?_⟩
    · change a z = s
      simp [z,w,hva,div_mul_cancel₀ _ hu]
    · change b z = t
      simp [z,div_mul_cancel₀ _ hvb]
  have hfin : Module.finrank ℝ E = Module.finrank ℝ Plane := by
    rw [hdim,Module.finrank_prod,Module.finrank_self]
  have hi : Injective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hs
  let E := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  exact ⟨E,ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

/-- Two scalar functions with independent differentials are precisely the
coordinate functions of a smooth local rectangular chart, after
subtracting their values at the intersection point. -/
public theorem exists_rectangular_chart_of_independent_scalar_differentials
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    {n : WithTop ℕ∞} (hn : n ≠ 0) {U : Set E} (hU : IsOpen U)
    {x : E} (hx : x ∈ U) {f g : E → ℝ}
    (hf : ContDiffOn ℝ n f U) (hg : ContDiffOn ℝ n g U)
    (hIndep : LinearIndependent ℝ ![fderiv ℝ f x, fderiv ℝ g x]) :
    ∃ (d : OpenPartialHomeomorph E Plane) (r : ℝ), 0 < r ∧ x ∈ d.source ∧
      d.source ⊆ U ∧ d.target = Ioo (-r) r ×ˢ Ioo (-r) r ∧
      d x = 0 ∧ EqOn d (fun z ↦ (f z - f x, g z - g x)) d.source ∧
      ContDiffOn ℝ n d d.source ∧ ContDiffOn ℝ n d.symm d.target := by
  let F (z : E) := (f z - f x, g z - g x)
  have hF : ContDiffOn ℝ n F U := (hf.sub contDiffOn_const).prodMk (hg.sub contDiffOn_const)
  have hFx := hF.contDiffAt (hU.mem_nhds hx)
  have hder : HasFDerivAt F ((fderiv ℝ f x).prod (fderiv ℝ g x)) x :=
    (((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt hn).hasFDerivAt.sub_const (f x)).prodMk
      (((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt hn).hasFDerivAt.sub_const (g x))
  have hInv : (fderiv ℝ F x).IsInvertible := hder.fderiv.symm ▸
    invertible_prod_of_linearIndependent hdim hIndep
  have hnear : U ∩ {y | (fderiv ℝ F y).IsInvertible} ∈ 𝓝 x :=
    inter_mem (hU.mem_nhds hx) ((hFx.continuousAt_fderiv hn).preimage_mem_nhds
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hInv))
  obtain ⟨W,hW,hWopen,hxW⟩ := mem_nhds_iff.mp hnear
  obtain ⟨D,hD⟩ := hInv
  have hderD : HasFDerivAt F (D : E →L[ℝ] Plane) x := hD.symm ▸ (hFx.differentiableAt hn).hasFDerivAt
  let d₁ := hFx.toOpenPartialHomeomorph F hderD hn
  let d₂ := d₁.restrOpen W hWopen
  have h₂src : d₂.source = d₁.source ∩ W := OpenPartialHomeomorph.restrOpen_source ..
  have h₂ : (d₂ : E → Plane) = F := by
    rw [OpenPartialHomeomorph.coe_restrOpen,ContDiffAt.toOpenPartialHomeomorph_coe]
  have hx₂ : x ∈ d₂.source := by
    rw [h₂src]
    exact ⟨hFx.mem_toOpenPartialHomeomorph_source hderD hn,hxW⟩
  have hxval : d₂ x = 0 := by rw [h₂]; simp [F]
  have h0 : (0 : Plane) ∈ d₂.target := hxval ▸ d₂.map_source hx₂
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (d₂.open_target.mem_nhds h0)
  let rect := Ioo (-r) r ×ˢ Ioo (-r) r
  have hrect : rect ⊆ d₂.target := by
    have heq : rect = Metric.ball (0 : Plane) r := by
      change Ioo (-r) r ×ˢ Ioo (-r) r = Metric.ball ((0 : ℝ),(0 : ℝ)) r
      rw [← ball_prod_same]
      simp only [Real.ball_eq_Ioo,zero_sub,zero_add]
    rw [heq]
    exact hball
  have hrectOpen : IsOpen rect := isOpen_Ioo.prod isOpen_Ioo
  let d := (d₂.symm.restrOpen rect hrectOpen).symm
  have hdtarget : d.target = rect := by
    change (d₂.symm.restrOpen rect hrectOpen).source = rect
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.mpr hrect
  have hsrc₂ : d.source ⊆ d₂.source := by
    intro z hz
    have hh := d.map_source hz
    have hz' : d₂.symm (d z) ∈ d₂.source := d₂.symm.map_source (hrect (hdtarget ▸ hh))
    have heq : d₂.symm (d z) = z := d.left_inv hz
    exact heq ▸ hz'
  have hsW : d.source ⊆ W := fun z hz ↦ (h₂src ▸ hsrc₂ hz).2
  have hdEq : (d : E → Plane) = F :=
    (OpenPartialHomeomorph.coe_restrOpen_symm (e := d₂.symm) _).trans h₂
  have hzero : (0 : Plane) ∈ d.target := by
    rw [hdtarget]
    exact ⟨⟨neg_neg_of_pos hr,hr⟩,⟨neg_neg_of_pos hr,hr⟩⟩
  have hdx : d.symm 0 = x := by
    change d₂.symm 0 = x
    rw [← hxval,d₂.left_inv hx₂]
  refine ⟨d,r,hr,hdx ▸ d.map_target hzero,fun z hz ↦ (hW (hsW hz)).1,hdtarget,
    by rw [hdEq]; simp [F],fun z _ ↦ congrFun hdEq z,?_,?_⟩
  · rw [hdEq]
    exact hF.mono (fun z hz ↦ (hW (hsW hz)).1)
  · intro z hz
    have hzW := hW (hsW (d.map_target hz))
    obtain ⟨L,hE⟩ := hzW.2
    have hFe := hF.contDiffAt (hU.mem_nhds hzW.1)
    have hEr : HasFDerivAt F (L : E →L[ℝ] Plane) (d.symm z) :=
      hE.symm ▸ (hFe.differentiableAt hn).hasFDerivAt
    exact (d.contDiffAt_symm hz (hdEq ▸ hEr) (hdEq ▸ hFe)).contDiffWithinAt

/-- The two open halves of a centered interval. The Boolean label
`true` denotes the positive half. -/
@[expose] public def rectangularChartHalf (r : ℝ) (positive : Bool) : Set ℝ :=
  if positive then Ioo 0 r else Ioo (-r) 0

private theorem rectangularChartHalf_open (r : ℝ) (h : Bool) : IsOpen (rectangularChartHalf r h) := by
  cases h
  · exact isOpen_Ioo
  · exact isOpen_Ioo

private theorem rectangularChartHalf_connected {r : ℝ} (hr : 0 < r) (s : Bool) :
    IsConnected (rectangularChartHalf r s) := by
  cases s
  · exact isConnected_Ioo (neg_neg_of_pos hr)
  · exact isConnected_Ioo hr

private theorem rectangularChartHalf_subset {r : ℝ} (hr : 0 < r) (s : Bool) :
    rectangularChartHalf r s ⊆ Ioo (-r) r := by
  cases s
  · exact Ioo_subset_Ioo le_rfl hr.le
  · exact Ioo_subset_Ioo (show -r ≤ 0 by linarith) le_rfl

private theorem rectangularChartHalf_ne_zero {r t : ℝ} {s : Bool} (ht : t ∈ rectangularChartHalf r s) :
    t ≠ 0 := by
  cases s
  · exact ht.2.ne
  · exact ht.1.ne'

private theorem rectangularChartHalf_unique {r t : ℝ} {s v : Bool}
    (ht : t ∈ rectangularChartHalf r s) (ht' : t ∈ rectangularChartHalf r v) : s = v := by
  cases s <;> cases v <;> first
  | rfl
  | exact (not_lt_of_ge ht'.1.le ht.2).elim
  | exact (not_lt_of_ge ht.1.le ht'.2).elim

private theorem exists_mem_rectangularChartHalf {r t : ℝ} (ht : t ∈ Ioo (-r) r) (hne : t ≠ 0) :
    ∃ b, t ∈ rectangularChartHalf r b := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨false,ht.1,h⟩
  · exact ⟨true,h,ht.2⟩

/-- The complement of the two axes in an actual rectangular chart is
the disjoint union of the four open connected material quadrants. -/
public theorem rectangularChart_quadrants {M : Type*} [TopologicalSpace M]
    (d : OpenPartialHomeomorph M Plane) {r : ℝ} (hr : 0 < r)
    (htarget : d.target = Ioo (-r) r ×ˢ Ioo (-r) r) :
    let Q (s : Bool × Bool) := d.symm '' (rectangularChartHalf r s.1 ×ˢ rectangularChartHalf r s.2)
    (∀ s, IsOpen (Q s) ∧ IsConnected (Q s)) ∧ Pairwise (Disjoint on Q) ∧
      {z ∈ d.source | (d z).1 ≠ 0 ∧ (d z).2 ≠ 0} = ⋃ s, Q s := by
  intro Q
  have hbox (s : Bool × Bool) :
      rectangularChartHalf r s.1 ×ˢ rectangularChartHalf r s.2 ⊆ d.target := by
    rw [htarget]
    exact prod_mono (rectangularChartHalf_subset hr s.1) (rectangularChartHalf_subset hr s.2)
  refine ⟨?_,?_,?_⟩
  · intro s
    exact ⟨d.isOpen_image_symm_of_subset_target
      ((rectangularChartHalf_open r s.1).prod (rectangularChartHalf_open r s.2)) (hbox s),
      ((rectangularChartHalf_connected hr s.1).prod (rectangularChartHalf_connected hr s.2)).image _
        (d.continuousOn_symm.mono (hbox s))⟩
  · intro s t hst
    refine disjoint_left.mpr ?_
    rintro _ ⟨v,hv,rfl⟩ ⟨w,hw,heq⟩
    obtain rfl := d.symm.injOn (hbox t hw) (hbox s hv) heq
    exact hst (Prod.ext (rectangularChartHalf_unique hv.1 hw.1)
      (rectangularChartHalf_unique hv.2 hw.2))
  · refine Subset.antisymm ?_ ?_
    · rintro z ⟨hz,hz₁,hz₂⟩
      have hzbox := htarget ▸ d.map_source hz
      obtain ⟨s,hs⟩ := exists_mem_rectangularChartHalf hzbox.1 hz₁
      obtain ⟨t,ht⟩ := exists_mem_rectangularChartHalf hzbox.2 hz₂
      exact mem_iUnion.mpr ⟨(s,t),d z,⟨hs,ht⟩,d.left_inv hz⟩
    · intro z hz
      obtain ⟨s,v,hv,rfl⟩ := mem_iUnion.mp hz
      have hv' := hbox s hv
      refine ⟨d.map_target hv',?_⟩
      rw [d.right_inv hv']
      exact ⟨rectangularChartHalf_ne_zero hv.1,rectangularChartHalf_ne_zero hv.2⟩

/-- At a crossing of two traces in a finite closed arrangement, the
other traces can be excluded from a rectangular chart. The two actual
traces are the axes, and the graph complement in the chart is the
disjoint union of the four open connected material quadrants. -/
public theorem exists_transverse_material_corner_chart
    {ι M E : Type*} [Finite ι] [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {n : WithTop ℕ∞} (hn : n ≠ 0)
    (C : ι → Set M) (hC : ∀ k, IsClosed (C k)) {i j : ι} (_hij : i ≠ j)
    (e : OpenPartialHomeomorph M E) {U : Set M} (hU : IsOpen U)
    {x : M} (hx : x ∈ U) (hxe : x ∈ e.source)
    (hNoThird : ∀ k, k ≠ i → k ≠ j → x ∉ C k)
    {f g : E → ℝ} (hf : ContDiffOn ℝ n f e.target) (hg : ContDiffOn ℝ n g e.target)
    (hIndep : LinearIndependent ℝ ![fderiv ℝ f (e x), fderiv ℝ g (e x)])
    (hFirst : ∀ z ∈ U ∩ e.source, z ∈ C i ↔ f (e z) = f (e x))
    (hSecond : ∀ z ∈ U ∩ e.source, z ∈ C j ↔ g (e z) = g (e x)) :
    ∃ (d : OpenPartialHomeomorph M Plane) (r : ℝ), 0 < r ∧ x ∈ d.source ∧
      d.source ⊆ U ∩ e.source ∧ d.target = Ioo (-r) r ×ˢ Ioo (-r) r ∧
      d x = 0 ∧ EqOn d (fun z ↦ (f (e z) - f (e x), g (e z) - g (e x))) d.source ∧
      ContDiffOn ℝ n (d ∘ e.symm) (e '' d.source) ∧
      ContDiffOn ℝ n (e ∘ d.symm) d.target ∧
      (∀ z ∈ d.source, (z ∈ C i ↔ (d z).1 = 0) ∧ (z ∈ C j ↔ (d z).2 = 0)) ∧
      (∀ z ∈ d.source, z ∈ (⋃ k, C k) ↔ (d z).1 = 0 ∨ (d z).2 = 0) ∧
      let Q (s : Bool × Bool) := d.symm '' (rectangularChartHalf r s.1 ×ˢ rectangularChartHalf r s.2)
      (∀ s, IsOpen (Q s) ∧ IsConnected (Q s)) ∧ Pairwise (Disjoint on Q) ∧
      d.source \ (⋃ k, C k) = ⋃ s, Q s := by
  classical
  let W := U \ ⋃ k : {k // k ≠ i ∧ k ≠ j}, C k.val
  have hW : IsOpen W := hU.sdiff (isClosed_iUnion_of_finite (fun k ↦ hC k.val))
  have hxW : x ∈ W := by
    refine ⟨hx,?_⟩
    intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    exact hNoThird k.val k.property.1 k.property.2 hk
  let V := e.target ∩ e.symm ⁻¹' W
  have hV : IsOpen V := e.isOpen_inter_preimage_symm hW
  have hxV : e x ∈ V := by
    refine ⟨e.map_source hxe,?_⟩
    change e.symm (e x) ∈ W
    rwa [e.left_inv hxe]
  obtain ⟨q,r,hr,hxq,hqV,hqTarget,hq0,hqEq,hq,hqinv⟩ :=
    exists_rectangular_chart_of_independent_scalar_differentials hdim hn hV hxV
      (hf.mono inter_subset_left) (hg.mono inter_subset_left) hIndep
  let d := e.trans q
  have hsource : d.source = e.source ∩ e ⁻¹' q.source := e.trans_source q
  have htarget : d.target = q.target := by
    rw [e.trans_target]
    exact inter_eq_left.mpr (fun z hz ↦ (hqV (q.map_target hz)).1)
  have hsub (z : M) (hz : z ∈ d.source) : z ∈ W ∧ z ∈ e.source := by
    rw [hsource] at hz
    have hWz : e.symm (e z) ∈ W := (hqV hz.2).2
    exact ⟨(e.left_inv hz.1) ▸ hWz,hz.1⟩
  have hdU : d.source ⊆ U ∩ e.source := fun z hz ↦ ⟨(hsub z hz).1.1,(hsub z hz).2⟩
  have hdq (z : M) (hz : z ∈ d.source) : d z = (f (e z) - f (e x),g (e z) - g (e x)) :=
    hqEq ((hsource ▸ hz).2)
  have hAxes (z : M) (hz : z ∈ d.source) :
      (z ∈ C i ↔ (d z).1 = 0) ∧ (z ∈ C j ↔ (d z).2 = 0) := by
    rw [hdq z hz]
    exact ⟨(hFirst z (hdU hz)).trans sub_eq_zero.symm,
      (hSecond z (hdU hz)).trans sub_eq_zero.symm⟩
  have hGraph (z : M) (hz : z ∈ d.source) :
      z ∈ (⋃ k, C k) ↔ (d z).1 = 0 ∨ (d z).2 = 0 := by
    constructor
    · intro h
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      by_cases hki : k = i
      · subst k; exact Or.inl ((hAxes z hz).1.mp hk)
      by_cases hkj : k = j
      · subst k; exact Or.inr ((hAxes z hz).2.mp hk)
      exact False.elim ((hsub z hz).1.2 (mem_iUnion.mpr ⟨⟨k,hki,hkj⟩,hk⟩))
    · rintro (hi | hj)
      · exact mem_iUnion.mpr ⟨i,(hAxes z hz).1.mpr hi⟩
      · exact mem_iUnion.mpr ⟨j,(hAxes z hz).2.mpr hj⟩
  have htarget' := htarget.trans hqTarget
  obtain ⟨hQ,hdQ,hCover⟩ := rectangularChart_quadrants d hr htarget'
  refine ⟨d,r,hr,?_,hdU,htarget',hq0,hdq,?_,?_,hAxes,hGraph,hQ,hdQ,?_⟩
  · rw [hsource]
    exact ⟨hxe,hxq⟩
  · refine (hq.mono ?_).congr ?_
    · rintro _ ⟨z,hz,rfl⟩
      exact (hsource ▸ hz).2
    · rintro _ ⟨z,hz,rfl⟩
      change q (e (e.symm (e z))) = q (e z)
      rw [e.left_inv (hdU hz).2]
  · refine (hqinv.mono htarget.subset).congr ?_
    intro z hz
    have hzq := q.map_target (htarget ▸ hz)
    exact e.right_inv ((hqV hzq).1)
  · refine Eq.trans ?_ hCover
    ext z
    constructor
    · rintro ⟨hz,hn⟩
      exact ⟨hz,(not_or.mp (fun h ↦ hn ((hGraph z hz).mpr h))).1,
        (not_or.mp (fun h ↦ hn ((hGraph z hz).mpr h))).2⟩
    · rintro ⟨hz,h₁,h₂⟩
      exact ⟨hz,fun h ↦ (not_or.mpr ⟨h₁,h₂⟩) ((hGraph z hz).mp h)⟩

private theorem zero_mem_closure_rectangularChartHalf {r : ℝ} (hr : 0 < r) (s : Bool) :
    (0 : ℝ) ∈ closure (rectangularChartHalf r s) := by
  cases s with
  | false =>
    change (0 : ℝ) ∈ closure (Ioo (-r) 0)
    rw [closure_Ioo (neg_neg_of_pos hr).ne]
    exact right_mem_Icc.mpr (neg_neg_of_pos hr).le
  | true =>
    change (0 : ℝ) ∈ closure (Ioo 0 r)
    rw [closure_Ioo hr.ne]
    exact left_mem_Icc.mpr hr.le

/-- The four punctured axis rays in a rectangular chart are actual
connected material sets. Each ray lies in the closure of its two
neighboring material quadrants. -/
public theorem rectangularChart_rays_border_quadrants {M : Type*} [TopologicalSpace M]
    (d : OpenPartialHomeomorph M Plane) {r : ℝ} (hr : 0 < r)
    (htarget : d.target = Ioo (-r) r ×ˢ Ioo (-r) r) :
    let ray₁ (s : Bool) := d.symm '' ({0} ×ˢ rectangularChartHalf r s)
    let ray₂ (s : Bool) := d.symm '' (rectangularChartHalf r s ×ˢ {0})
    let Q (s t : Bool) := d.symm '' (rectangularChartHalf r s ×ˢ rectangularChartHalf r t)
    (∀ s, IsConnected (ray₁ s) ∧ IsConnected (ray₂ s)) ∧
    (∀ s, ray₁ s = {z ∈ d.source | (d z).1 = 0 ∧ (d z).2 ∈ rectangularChartHalf r s}) ∧
    (∀ s, ray₂ s = {z ∈ d.source | (d z).1 ∈ rectangularChartHalf r s ∧ (d z).2 = 0}) ∧
    ∀ s t, ray₁ t ⊆ closure (Q s t) ∧ ray₂ s ⊆ closure (Q s t) := by
  intro ray₁ ray₂ Q
  have h0 : ({0} : Set ℝ) ⊆ Ioo (-r) r := singleton_subset_iff.mpr ⟨neg_neg_of_pos hr,hr⟩
  have hR₁ (s : Bool) : {0} ×ˢ rectangularChartHalf r s ⊆ d.target := by
    rw [htarget]
    exact prod_mono h0 (rectangularChartHalf_subset hr s)
  have hR₂ (s : Bool) : rectangularChartHalf r s ×ˢ {0} ⊆ d.target := by
    rw [htarget]
    exact prod_mono (rectangularChartHalf_subset hr s) h0
  refine ⟨?_,?_,?_,?_⟩
  · intro s
    exact ⟨(isConnected_singleton.prod (rectangularChartHalf_connected hr s)).image _
      (d.continuousOn_symm.mono (hR₁ s)),
      ((rectangularChartHalf_connected hr s).prod isConnected_singleton).image _
        (d.continuousOn_symm.mono (hR₂ s))⟩
  · intro s
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v,hv,rfl⟩
      have hv' := hR₁ s hv
      refine ⟨d.map_target hv',?_⟩
      rw [d.right_inv hv']
      exact ⟨hv.1,hv.2⟩
    · rintro z ⟨hz,hv⟩
      exact ⟨d z,hv,d.left_inv hz⟩
  · intro s
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v,hv,rfl⟩
      have hv' := hR₂ s hv
      refine ⟨d.map_target hv',?_⟩
      rw [d.right_inv hv']
      exact ⟨hv.1,hv.2⟩
    · rintro z ⟨hz,hv⟩
      exact ⟨d z,hv,d.left_inv hz⟩
  · intro s t
    constructor
    · rintro _ ⟨v,hv,rfl⟩
      apply mem_closure_image (d.continuousOn_symm.continuousAt (d.open_target.mem_nhds (hR₁ t hv)))
      rw [closure_prod_eq]
      have hv₁ : v.1 = 0 := hv.1
      exact ⟨hv₁.symm ▸ zero_mem_closure_rectangularChartHalf hr s,subset_closure hv.2⟩
    · rintro _ ⟨v,hv,rfl⟩
      apply mem_closure_image (d.continuousOn_symm.continuousAt (d.open_target.mem_nhds (hR₂ s hv)))
      rw [closure_prod_eq]
      have hv₂ : v.2 = 0 := hv.2
      exact ⟨subset_closure hv.1,hv₂.symm ▸ zero_mem_closure_rectangularChartHalf hr t⟩

/-- A nonzero derivative determines the actual signs of the two
one-sided curve germs. The increments stay in the prescribed
rectangular half-interval, positive on the right exactly when the
derivative is positive, and positive on the left exactly when it is
negative. -/
public theorem eventually_mem_rectangularChartHalf_of_hasDerivAt
    {f : ℝ → ℝ} {t df r : ℝ} (hf : HasDerivAt f df t) (hne : df ≠ 0) (hr : 0 < r) :
    (∀ᶠ s in 𝓝[>] t, f s - f t ∈ rectangularChartHalf r (decide (0 < df))) ∧
      ∀ᶠ s in 𝓝[<] t, f s - f t ∈ rectangularChartHalf r (decide (df < 0)) := by
  have hconst : Tendsto (fun _ : ℝ ↦ f t) (𝓝 t) (𝓝 (f t)) := tendsto_const_nhds
  have hlim : Tendsto (fun s ↦ f s - f t) (𝓝 t) (𝓝 0) := by
    simpa only [sub_self] using hf.continuousAt.tendsto.sub hconst
  have hnear := hlim.eventually (Ioo_mem_nhds (neg_neg_of_pos hr) hr)
  obtain ⟨hleft,hright⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hf
  constructor
  · have hsmall := hnear.filter_mono (nhdsWithin_le_nhds : 𝓝[>] t ≤ 𝓝 t)
    have hside : ∀ᶠ s in 𝓝[>] t, s ∈ Ioi t := self_mem_nhdsWithin
    by_cases hp : 0 < df
    · filter_upwards [hsmall,hside,hright.eventually (Ioi_mem_nhds hp)] with s hs hst hSlope
      rw [slope_def_field,lt_div_iff₀ (sub_pos.mpr hst),zero_mul] at hSlope
      simpa [rectangularChartHalf,hp] using (show f s - f t ∈ Ioo 0 r from ⟨hSlope,hs.2⟩)
    · have hn : df < 0 := (lt_or_gt_of_ne hne).resolve_right hp
      filter_upwards [hsmall,hside,hright.eventually (Iio_mem_nhds hn)] with s hs hst hSlope
      rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr hst),zero_mul] at hSlope
      simpa [rectangularChartHalf,hp] using (show f s - f t ∈ Ioo (-r) 0 from ⟨hs.1,hSlope⟩)
  · have hsmall := hnear.filter_mono (nhdsWithin_le_nhds : 𝓝[<] t ≤ 𝓝 t)
    have hside : ∀ᶠ s in 𝓝[<] t, s ∈ Iio t := self_mem_nhdsWithin
    by_cases hn : df < 0
    · filter_upwards [hsmall,hside,hleft.eventually (Iio_mem_nhds hn)] with s hs hst hSlope
      rw [slope_def_field,div_lt_iff_of_neg (sub_neg.mpr hst),zero_mul] at hSlope
      simpa [rectangularChartHalf,hn] using (show f s - f t ∈ Ioo 0 r from ⟨hSlope,hs.2⟩)
    · have hp : 0 < df := (lt_or_gt_of_ne hne).resolve_left hn
      filter_upwards [hsmall,hside,hleft.eventually (Ioi_mem_nhds hp)] with s hs hst hSlope
      rw [slope_def_field,lt_div_iff_of_neg (sub_neg.mpr hst),zero_mul] at hSlope
      simpa [rectangularChartHalf,hn] using (show f s - f t ∈ Ioo (-r) 0 from ⟨hs.1,hSlope⟩)

end LeanGeometry.Ilmanen1995
