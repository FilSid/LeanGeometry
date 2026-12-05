module

public import LeanGeometry.Ilmanen1995.SmoothChordBands
public import LeanGeometry.Ilmanen1995.InnerPolygonAnnulus
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Real branches of an actual periodic chord collar -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "Circle₁" => AddCircle (1 : ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => I ×ˢ I

private noncomputable def unitAngularBranch (a : ℝ) :
    OpenPartialHomeomorph ℝ Circle₁ :=
  letI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  AddCircle.openPartialHomeomorphCoe 1 a

private noncomputable def unitAngularBranchProduct (a : ℝ) :
    OpenPartialHomeomorph Plane (Circle₁ × ℝ) :=
  (unitAngularBranch a).prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph

/-- Cut one angular branch of the same periodic collar and use the
unique real representative in the open interval of length one. -/
public noncomputable def realPeriodicCollar {E : Type*} [TopologicalSpace E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (a : ℝ) : OpenPartialHomeomorph E Plane :=
  e.trans (unitAngularBranchProduct a).symm

/-- The inverse of each branch reads the same material point through
the original periodic collar. -/
public theorem realPeriodicCollar_symm_apply {E : Type*} [TopologicalSpace E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (a : ℝ) (z : Plane) :
    (realPeriodicCollar e a).symm z = e.symm ((z.1 : Circle₁),z.2) := by rfl

/-- The real branch accepts every normal height allowed by the
original collar, at each real angle strictly inside its branch. -/
public theorem realPeriodicCollar_mem_target_iff {E : Type*} [TopologicalSpace E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (a : ℝ) (z : Plane) :
    z ∈ (realPeriodicCollar e a).target ↔
      z.1 ∈ Ioo a (a+1) ∧ ((z.1 : Circle₁),z.2) ∈ e.target := by
  change z ∈ ((unitAngularBranchProduct a).trans e.symm).source ↔ _
  rw [OpenPartialHomeomorph.trans_source]
  unfold unitAngularBranchProduct
  rw [OpenPartialHomeomorph.prod_source]
  simp [unitAngularBranch,mem_preimage]

/-- All branches give the same periodic angular and normal coordinates
on their domains. -/
public theorem realPeriodicCollar_read {E : Type*} [TopologicalSpace E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (a : ℝ) {x : E}
    (hx : x ∈ (realPeriodicCollar e a).source) :
    (((realPeriodicCollar e a x).1 : Circle₁),(realPeriodicCollar e a x).2) = e x := by
  let b := unitAngularBranchProduct a
  have hxB : e x ∈ b.target := hx.2
  exact b.right_inv hxB

/-- The branch uses an interval of length one, including its original
normal coordinate. -/
public theorem realPeriodicCollar_longitudinal_mem {E : Type*} [TopologicalSpace E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (a : ℝ) {x : E}
    (hx : x ∈ (realPeriodicCollar e a).source) :
    (realPeriodicCollar e a x).1 ∈ Ioo a (a+1) :=
  ((realPeriodicCollar_mem_target_iff e a _).mp ((realPeriodicCollar e a).map_source hx)).1

private theorem unitCircle_int_difference {u v : ℝ}
    (h : (u : Circle₁) = v) : ∃ n : ℤ, (n : ℝ) = v-u := by
  have hSub : ((v-u : ℝ) : Circle₁) = 0 := by
    rw [AddCircle.coe_sub, ← h,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hSub
  exact ⟨n,by simpa only [zsmul_eq_mul,mul_one] using hn⟩

/-- On any connected common chart region, two real branches differ
by a single integer translation of the longitudinal coordinate.
The normal coordinate is identical on that overlap. -/
public theorem realPeriodicCollar_integer_transition {E : Type*} [TopologicalSpace E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (a b : ℝ) {W : Set E}
    (hW : IsConnected W) (hA : W ⊆ (realPeriodicCollar e a).source)
    (hB : W ⊆ (realPeriodicCollar e b).source) :
    ∃ n : ℤ, ∀ x ∈ W,
      realPeriodicCollar e b x = ((realPeriodicCollar e a x).1+(n : ℝ),
        (realPeriodicCollar e a x).2) := by
  let d := realPeriodicCollar e a
  let d' := realPeriodicCollar e b
  let f (y : E) := (d' y).1 - (d y).1
  have hF : ContinuousOn f W :=
    (continuous_fst.comp_continuousOn (d'.continuousOn.mono hB)).sub
      (continuous_fst.comp_continuousOn (d.continuousOn.mono hA))
  have hInt (y : E) (hy : y ∈ W) : ∃ n : ℤ, (n : ℝ) = f y :=
    unitCircle_int_difference (congrArg Prod.fst
      ((realPeriodicCollar_read e a (hA hy)).trans (realPeriodicCollar_read e b (hB hy)).symm))
  obtain ⟨y₀,hy₀⟩ := hW.nonempty
  obtain ⟨n,hn⟩ := hInt y₀ hy₀
  have hOrd := (hW.isPreconnected.image f hF).ordConnected
  have hConst (y : E) (hy : y ∈ W) : f y = n := by
    obtain ⟨m,hm⟩ := hInt y hy
    rw [← hm]
    rcases lt_trichotomy m n with hmn | hmn | hnm
    · have hGap : (m : ℝ)+1 ≤ n := by exact_mod_cast hmn
      have hMem : (m : ℝ)+1/2 ∈ f '' W := by
        refine hOrd.out ⟨y,hy,hm.symm⟩ ⟨y₀,hy₀,hn.symm⟩ ?_
        exact ⟨by linarith,by linarith⟩
      obtain ⟨w,hw,hwEq⟩ := hMem
      obtain ⟨j,hj⟩ := hInt w hw
      have hEq : (j : ℝ) = (m : ℝ)+1/2 := hj.trans hwEq
      have hL : m < j := by exact_mod_cast (show (m : ℝ)<j by linarith)
      have hR : j < m+1 := by exact_mod_cast (show (j : ℝ)<(m : ℝ)+1 by linarith)
      omega
    · rw [hmn]
    · have hGap : (n : ℝ)+1 ≤ m := by exact_mod_cast hnm
      have hMem : (n : ℝ)+1/2 ∈ f '' W :=
        hOrd.out ⟨y₀,hy₀,hn.symm⟩ ⟨y,hy,hm.symm⟩ ⟨by linarith,by linarith⟩
      obtain ⟨w,hw,hwEq⟩ := hMem
      obtain ⟨j,hj⟩ := hInt w hw
      have hEq : (j : ℝ) = (n : ℝ)+1/2 := hj.trans hwEq
      have hL : n < j := by exact_mod_cast (show (n : ℝ)<j by linarith)
      have hR : j < n+1 := by exact_mod_cast (show (j : ℝ)<(n : ℝ)+1 by linarith)
      omega
  refine ⟨n,fun y hy ↦ Prod.ext ?_ ?_⟩
  · exact sub_eq_iff_eq_add'.mp (hConst y hy)
  · have h := (realPeriodicCollar_read e b (hB hy)).trans (realPeriodicCollar_read e a (hA hy)).symm
    have hs := congrArg (Prod.snd : Circle₁ × ℝ → ℝ) h
    exact hs

/-- The branch-free interpolation using the given periodic collar.
Its inner edge retains the original affine chord parameter. -/
@[expose] public noncomputable def periodicCollarChordBand
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (p q : E) (z : Plane) : E :=
  let w := e (lineMap p q z.1)
  e.symm (w.1,(1-z.2)*w.2)

/-- The real and periodic interpolations are the same actual material
map wherever the chord point belongs to the chosen lift. Equality is
for every normal interpolation parameter. -/
public theorem materialChordBand_eq_periodicCollarChordBand
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (a : ℝ) (p q : E) (z : Plane)
    (hz : lineMap p q z.1 ∈ (realPeriodicCollar e a).source) :
    materialChordBand (realPeriodicCollar e a) p q z = periodicCollarChordBand e p q z := by
  have h := realPeriodicCollar_read e a hz
  unfold materialChordBand periodicCollarChordBand chordBandCoordinate
  rw [realPeriodicCollar_symm_apply]
  have hL := congrArg (Prod.fst : Circle₁ × ℝ → Circle₁) h
  have hH := congrArg (Prod.snd : Circle₁ × ℝ → ℝ) h
  exact congrArg e.symm (Prod.ext hL (congrArg (fun v : ℝ ↦ (1-z.2)*v) hH))


private noncomputable def unitCircleHomeo : Circle₁ ≃ₜ Circle :=
  AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)

private theorem unitCircleHomeo_coe (s : ℝ) :
    unitCircleHomeo (s : Circle₁) = Circle.exp ((2*Real.pi)*s) := by
  rw [unitCircleHomeo,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,div_one]

/-- Smooth circle-valued and normal coordinates induce smooth actual
real branches. Smoothness of the inverse is read in the original
periodic parametrization on its genuine open coordinate domain. -/
public theorem realPeriodicCollar_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (a : ℝ)
    (hAngle : ContDiffOn ℝ n
      (fun y ↦ (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
        (e y).1 : ℂ)) e.source)
    (hHeight : ContDiffOn ℝ n (fun y ↦ (e y).2) e.source)
    (hInverse : ContDiffOn ℝ n (fun z : Plane ↦ e.symm ((z.1 : Circle₁),z.2))
      {z : Plane | ((z.1 : Circle₁),z.2) ∈ e.target}) :
    ContDiffOn ℝ n (realPeriodicCollar e a) (realPeriodicCollar e a).source ∧
      ContDiffOn ℝ n (realPeriodicCollar e a).symm (realPeriodicCollar e a).target := by
  let d := realPeriodicCollar e a
  let s (y : E) := (d y).1
  have hSrc : d.source ⊆ e.source := fun _ hx ↦ hx.1
  have hHeightEq : EqOn (fun y ↦ (e y).2) (fun y ↦ (d y).2) d.source :=
    fun _ hy ↦ (congrArg (Prod.snd : Circle₁ × ℝ → ℝ) (realPeriodicCollar_read e a hy)).symm
  have hSD : ContDiffOn ℝ n s d.source := by
    intro x hx
    let k := 2 * Real.pi
    have hk : 0 < k := mul_pos (by norm_num) Real.pi_pos
    let σ (y : E) := unitCircleHomeo (e y).1
    let rot : Circle := Circle.exp (-(k*s x))
    let Z (y : E) := (rot * σ y : Circle)
    have hZ : ContDiffOn ℝ n (fun y ↦ (Z y : ℂ)) e.source := by
      have hA : ContDiffOn ℝ n (fun y ↦ (σ y : ℂ)) e.source := hAngle
      have hRot : ContDiffOn ℝ n (fun _ : E ↦ (rot : ℂ)) e.source := contDiffOn_const
      simpa only [Z,Circle.coe_mul] using hRot.mul hA
    have hRead (y : E) (hy : y ∈ d.source) :
        Z y = Circle.exp (k*(s y-s x)) := by
      have hAngleEq : ((s y : ℝ) : Circle₁) = (e y).1 :=
        congrArg (Prod.fst : Circle₁ × ℝ → Circle₁) (realPeriodicCollar_read e a hy)
      have hσ : σ y = Circle.exp (k*s y) := by
        change unitCircleHomeo (e y).1 = _
        rw [← hAngleEq,unitCircleHomeo_coe]
      change rot * σ y = _
      rw [hσ,show rot = Circle.exp (-(k*s x)) from rfl,← Circle.exp_add]
      congr 1
      ring
    have hZx : Z x = 1 := by rw [hRead x hx,sub_self,mul_zero,Circle.exp_zero]
    let w (y : E) := (Z y : ℂ).im
    have hwC : ContDiffAt ℝ n w x :=
      Complex.imCLM.contDiff.contDiffAt.comp x (hZ.contDiffAt (e.open_source.mem_nhds (hSrc hx)))
    have hwx : w x = 0 := by simp [w,hZx]
    have hArc : ContDiffAt ℝ n Real.arcsin (w x) := by
      rw [hwx]
      exact Real.contDiffAt_arcsin (by norm_num) (by norm_num)
    have hG : ContDiffAt ℝ n (fun y ↦ s x + Real.arcsin (w y) / k) x :=
      contDiffAt_const.add ((hArc.comp x hwC).div_const k)
    have hsC : ContinuousAt s x :=
      continuous_fst.continuousAt.comp
        (d.continuousOn.continuousAt (d.open_source.mem_nhds hx))
    have hL : ContinuousAt (fun y ↦ k*(s y-s x)) x :=
      continuousAt_const.mul (hsC.sub continuousAt_const)
    have hMid : k*(s x-s x) ∈ Ioo (-Real.pi/2) (Real.pi/2) := by
      simpa only [sub_self,mul_zero] using
        (show (0 : ℝ) ∈ Ioo (-Real.pi/2) (Real.pi/2) from
          ⟨div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) (by norm_num),half_pos Real.pi_pos⟩)
    have hNear : ∀ᶠ y in 𝓝 x, k*(s y-s x) ∈ Ioo (-Real.pi/2) (Real.pi/2) :=
      hL.preimage_mem_nhds (isOpen_Ioo.mem_nhds hMid)
    have hBase : ∀ᶠ y in 𝓝 x, y ∈ d.source := d.open_source.mem_nhds hx
    have hGerm : s =ᶠ[𝓝 x] fun y ↦ s x + Real.arcsin (w y) / k := by
      filter_upwards [hBase,hNear] with y hy hS
      have hSin : w y = Real.sin (k*(s y-s x)) := by
        unfold w
        rw [hRead y hy,Circle.coe_exp,Complex.exp_mul_I]
        simp only [Complex.add_im,Complex.mul_I_im,Complex.cos_ofReal_im,Complex.sin_ofReal_re,zero_add]
      have hLow : -(Real.pi/2) ≤ k*(s y-s x) := by simpa only [neg_div] using hS.1.le
      rw [hSin,Real.arcsin_sin hLow hS.2.le,mul_div_cancel_left₀ _ hk.ne']
      ring
    exact (hG.congr_of_eventuallyEq hGerm).contDiffWithinAt
  refine ⟨?_,?_⟩
  · have hSnd := (hHeight.mono hSrc).congr hHeightEq.symm
    exact hSD.prodMk hSnd
  · exact (hInverse.mono (fun z hz ↦ ((realPeriodicCollar_mem_target_iff e a z).mp hz).2)).congr
      (fun z _ ↦ realPeriodicCollar_symm_apply e a z)


/-- Actual inscribed chords of the fixed negative collar level have
genuine smooth real collar branches at a uniform choice of mesh width.
The branch contains every normal segment from the chord to zero,
including both endpoint fibers. -/
public theorem exists_uniform_realPeriodicCollar_chord_mesh
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω} (hn : 1 ≤ n)
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) {R h : ℝ} (hR : 0 < R)
    (hBand : (univ : Set Circle₁) ×ˢ Ioo (-R) R ⊆ e.target)
    (hh : h ∈ Ioo (-R) 0)
    (hAngle : ContDiffOn ℝ n
      (fun y ↦ (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
        (e y).1 : ℂ)) e.source)
    (hHeight : ContDiffOn ℝ n (fun y ↦ (e y).2) e.source)
    (hInverse : ContDiffOn ℝ n (fun z : Plane ↦ e.symm ((z.1 : Circle₁),z.2))
      {z : Plane | ((z.1 : Circle₁),z.2) ∈ e.target}) :
    let γ := fun t : ℝ ↦ e.symm ((t : Circle₁),h)
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ I, ∀ b ∈ I, a < b → b-a < δ →
      ∃ c : ℝ,
        let d := realPeriodicCollar e c
        let l := lineMap (γ a) (γ b)
        ContDiffOn ℝ n d d.source ∧ ContDiffOn ℝ n d.symm d.target ∧
        MapsTo l I d.source ∧
        (∀ t ∈ I, 0 < deriv (fun u ↦ (d (l u)).1) t) ∧
        (∀ t ∈ I, (d (l t)).2 < 0) ∧
        ∀ t ∈ I, {(d (l t)).1} ×ˢ Icc (d (l t)).2 0 ⊆ d.target := by
  intro γ
  let cut (x : ℝ) := x - 1/2
  let d (x : ℝ) := realPeriodicCollar e (cut x)
  let W (x : ℝ) := (d x).source ∩ (fun y ↦ (d x y).2) ⁻¹' Ioo (-R) 0
  let q (x : ℝ) (y : E) := (d x y).1
  have hD (x : ℝ) :
      ContDiffOn ℝ n (d x) (d x).source ∧ ContDiffOn ℝ n (d x).symm (d x).target :=
    realPeriodicCollar_contDiff e (cut x) hAngle hHeight hInverse
  have hTarget (s v : ℝ) (hv : v ∈ Ioo (-R) R) : ((s : Circle₁),v) ∈ e.target :=
    hBand ⟨mem_univ _,hv⟩
  have hLiftT (x t : ℝ) (ht : t ∈ Ioo (cut x) (cut x+1)) :
      ((t,h) : Plane) ∈ (d x).target :=
    (realPeriodicCollar_mem_target_iff e (cut x) _).mpr ⟨ht,hTarget t h ⟨hh.1,hh.2.trans hR⟩⟩
  have hΓ : ContDiff ℝ 1 γ := by
    apply contDiffOn_univ.mp
    have hF : ContDiff ℝ 1 (fun t : ℝ ↦ ((t,h) : Plane)) := contDiff_id.prodMk contDiff_const
    exact (hInverse.of_le hn).comp hF.contDiffOn (fun t _ ↦ hTarget t h ⟨hh.1,hh.2.trans hR⟩)
  have hO (x : ℝ) : IsOpen (W x) :=
    (continuous_snd.comp_continuousOn (d x).continuousOn).isOpen_inter_preimage
      (d x).open_source isOpen_Ioo
  have hDRead (x t : ℝ) (ht : t ∈ Ioo (cut x) (cut x+1)) : d x (γ t) = (t,h) := by
    change d x (e.symm ((t : Circle₁),h)) = _
    rw [← realPeriodicCollar_symm_apply e (cut x) (t,h)]
    exact (d x).right_inv (hLiftT x t ht)
  have hAt (x : ℝ) : x ∈ Ioo (cut x) (cut x+1) := by
    change cut x < x ∧ x < cut x+1
    constructor <;> dsimp [cut] <;> linarith
  have hxW (x : ℝ) : γ x ∈ W x := by
    refine ⟨?_,?_⟩
    · have hSource := (d x).map_target (hLiftT x x (hAt x))
      exact hSource
    · change (d x (γ x)).2 ∈ Ioo (-R) 0
      rw [hDRead x x (hAt x)]
      exact hh
  have hQ (x : ℝ) : ContDiffOn ℝ 1 (q x) (W x) :=
    contDiff_fst.comp_contDiffOn (((hD x).1.of_le hn).mono inter_subset_left)
  have hCore (x : ℝ) : q x ∘ γ =ᶠ[𝓝 x] id := by
    have hN : ∀ᶠ t in 𝓝 x, t ∈ Ioo (cut x) (cut x+1) := isOpen_Ioo.mem_nhds (hAt x)
    filter_upwards [hN] with t ht
    change (d x (γ t)).1 = t
    rw [hDRead x t ht]
  choose r hr hLocal using fun x : I ↦ exists_longitudinal_chord_positive_neighborhood
    hΓ (hO x.val) (hQ x.val) (hxW x.val) (hCore x.val)
  let V (x : I) := Metric.ball x.val (r x)
  have hCover : I ⊆ ⋃ x, V x :=
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hr ⟨x,hx⟩)⟩
  obtain ⟨δ,hδ,hAll⟩ := lebesgue_number_lemma_of_metric isCompact_Icc (fun _ ↦ Metric.isOpen_ball) hCover
  refine ⟨δ,hδ,fun a ha b _ hab hShort ↦ ?_⟩
  obtain ⟨x,hx⟩ := hAll a ha
  have haV := hx (Metric.mem_ball_self hδ)
  have hbV := hx (Metric.mem_ball.mpr (by rwa [Real.dist_eq,abs_of_pos (sub_pos.mpr hab)]))
  obtain ⟨hMap,hPos⟩ := hLocal x a haV b hbV hab
  refine ⟨cut x.val,(hD x.val).1,(hD x.val).2,fun _ hT ↦ (hMap hT).1,hPos,
    fun _ hT ↦ (hMap hT).2.2,?_⟩
  intro t ht z hz
  have hPt := hMap ht
  have hz₁ : z.1 ∈ Ioo (cut x.val) (cut x.val+1) := by
    rw [mem_singleton_iff.mp hz.1]
    exact realPeriodicCollar_longitudinal_mem e (cut x.val) hPt.1
  have hz₂ : z.2 ∈ Ioo (-R) R := ⟨hPt.2.1.trans_le hz.2.1,hz.2.2.trans_lt hR⟩
  exact (realPeriodicCollar_mem_target_iff e (cut x.val) z).mpr ⟨hz₁,hTarget _ _ hz₂⟩


/-- The region of one chord band in periodic collar coordinates. Its
points lie between the actual chord and the zero section at the same
angular coordinate. -/
@[expose] public noncomputable def periodicCollarChordBandRegion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (p q : E) : Set E :=
  {y ∈ e.source | ∃ t ∈ I, (e y).1 = (e (lineMap p q t)).1 ∧
    (e y).2 ∈ Icc (e (lineMap p q t)).2 0}

/-- On a chord contained in one real lift, its induced region agrees
exactly with the periodically defined region. -/
public theorem materialChordBandRegion_eq_periodicCollarChordBandRegion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (a : ℝ) (p q : E)
    (hChord : MapsTo (lineMap p q) I (realPeriodicCollar e a).source) :
    materialChordBandRegion (realPeriodicCollar e a) p q = periodicCollarChordBandRegion e p q := by
  let d := realPeriodicCollar e a
  ext y
  constructor
  · rintro ⟨hy,t,ht,hL,hN⟩
    have hyD := realPeriodicCollar_read e a hy
    have htD := realPeriodicCollar_read e a (hChord ht)
    have hy₁ := congrArg (Prod.fst : Circle₁ × ℝ → Circle₁) hyD
    have hy₂ := congrArg (Prod.snd : Circle₁ × ℝ → ℝ) hyD
    have ht₁ := congrArg (Prod.fst : Circle₁ × ℝ → Circle₁) htD
    have ht₂ := congrArg (Prod.snd : Circle₁ × ℝ → ℝ) htD
    refine ⟨hy.1,t,ht,?_,?_⟩
    · rw [← hy₁,← ht₁]
      exact congrArg ((↑) : ℝ → Circle₁) hL
    · rw [← hy₂,← ht₂]
      exact hN
  · rintro ⟨hy,t,ht,hL,hN⟩
    have htD := realPeriodicCollar_read e a (hChord ht)
    have ht₁ := congrArg (Prod.fst : Circle₁ × ℝ → Circle₁) htD
    have ht₂ := congrArg (Prod.snd : Circle₁ × ℝ → ℝ) htD
    let z : Plane := ((d (lineMap p q t)).1,(e y).2)
    have hZ : ((z.1 : Circle₁),z.2) = e y := Prod.ext (ht₁.trans hL.symm) rfl
    have hzT : z ∈ d.target :=
      (realPeriodicCollar_mem_target_iff e a z).mpr
        ⟨realPeriodicCollar_longitudinal_mem e a (hChord ht),hZ.symm ▸ e.map_source hy⟩
    have hzY : d.symm z = y := by
      change (realPeriodicCollar e a).symm z = y
      rw [realPeriodicCollar_symm_apply,hZ,e.left_inv hy]
    have hyS : y ∈ d.source := hzY ▸ d.map_target hzT
    have hyZ : d y = z := hzY ▸ d.right_inv hzT
    refine ⟨hyS,t,ht,?_,?_⟩
    · change (d y).1 = _
      rw [hyZ]
    · change (d y).2 ∈ Icc (d (lineMap p q t)).2 0
      rw [hyZ,ht₂]
      exact hN

private theorem replace_chordTriangle_on_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}
    {f g : Plane → E} {V : Set Plane} (hV : IsOpen V) (hTri : standardCoordinateTriangle ⊆ V)
    (hEq : EqOn g f V)
    (hf : ∃ U : Set Plane, IsOpen U ∧ standardCoordinateTriangle ⊆ U ∧
      ContDiffOn ℝ n f U ∧ IsClosedEmbedding (fun z : standardCoordinateTriangle ↦ f z.val) ∧
      ∀ z ∈ standardCoordinateTriangle, Injective (fderiv ℝ f z)) :
    ∃ U : Set Plane, IsOpen U ∧ standardCoordinateTriangle ⊆ U ∧
      ContDiffOn ℝ n g U ∧ IsClosedEmbedding (fun z : standardCoordinateTriangle ↦ g z.val) ∧
      ∀ z ∈ standardCoordinateTriangle, Injective (fderiv ℝ g z) := by
  obtain ⟨U,hU,hT,hC,hEmb,hD⟩ := hf
  refine ⟨U∩V,hU.inter hV,fun z hz ↦ ⟨hT hz,hTri hz⟩,
    hC.congr_mono (fun z hz ↦ hEq hz.2) inter_subset_left,?_,?_⟩
  · have hF : (fun z : standardCoordinateTriangle ↦ g z.val) =
        fun z : standardCoordinateTriangle ↦ f z.val := funext (fun z ↦ hEq (hTri z.property))
    rw [hF]
    exact hEmb
  · intro z hz
    have hN : ∀ᶠ y in 𝓝 z, y ∈ V := hV.mem_nhds (hTri hz)
    have hGerm : g =ᶠ[𝓝 z] f := hN.mono (fun _ hy ↦ hEq hy)
    rw [hGerm.fderiv_eq]
    exact hD z hz

/-- The canonical periodic map, independently of the chosen real lift,
gives two embedded smooth nondegenerate faces with exact common
diagonal and exact material band as their union. -/
public theorem periodicCollarChordBand_two_triangles_of_lift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω} (hn : n ≠ 0)
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (a : ℝ) (p q : E)
    (he : ContDiffOn ℝ n (realPeriodicCollar e a) (realPeriodicCollar e a).source)
    (hei : ContDiffOn ℝ n (realPeriodicCollar e a).symm (realPeriodicCollar e a).target)
    (hChord : MapsTo (lineMap p q) I (realPeriodicCollar e a).source)
    (hLong : ∀ t ∈ I, 0 < deriv (fun u ↦ (realPeriodicCollar e a (lineMap p q u)).1) t)
    (hHeight : ∀ t ∈ I, (realPeriodicCollar e a (lineMap p q t)).2 < 0)
    (hBand : ∀ t ∈ I, {(realPeriodicCollar e a (lineMap p q t)).1} ×ˢ
       Icc (realPeriodicCollar e a (lineMap p q t)).2 0 ⊆ (realPeriodicCollar e a).target) :
    let P := periodicCollarChordBand e p q
    let Q := P ∘ radialWedgeFlip
    let Δ := standardCoordinateTriangle
    ((∀ f ∈ ({P,Q} : Set (Plane → E)), ∃ U : Set Plane, IsOpen U ∧ Δ ⊆ U ∧
      ContDiffOn ℝ n f U ∧ IsClosedEmbedding (fun z : Δ ↦ f z.val) ∧
      ∀ z ∈ Δ, Injective (fderiv ℝ f z))) ∧
      P '' Δ ∪ Q '' Δ = periodicCollarChordBandRegion e p q ∧
      P '' Δ ∩ Q '' Δ = (fun t : ℝ ↦ P (t,1-t)) '' I ∧
      ∀ t ∈ I, P (1-t,t) = Q (t,1-t) := by
  intro P Q Δ
  let d := realPeriodicCollar e a
  let F := materialChordBand d p q
  let G := F ∘ radialWedgeFlip
  let V := (fun z : Plane ↦ lineMap p q z.1) ⁻¹' d.source
  have hV : IsOpen V := d.open_source.preimage (lineMap_continuous.comp continuous_fst)
  have hEq : EqOn P F V :=
    fun z hz ↦ (materialChordBand_eq_periodicCollarChordBand e a p q z hz).symm
  obtain ⟨hFace,hImage,hInter,hSeam⟩ :=
    materialChordBand_two_triangles hn d he hei p q hChord hLong hHeight hBand
  have hV₁ : Δ ⊆ V := fun z hz ↦ hChord hz.1
  let V₂ := radialWedgeFlip ⁻¹' V
  have hO₂ : IsOpen V₂ := hV.preimage (show Continuous radialWedgeFlip by
    unfold radialWedgeFlip; fun_prop)
  have hV₂ : Δ ⊆ V₂ := by
    intro z hz
    exact hChord ⟨sub_nonneg.mpr hz.1.2,sub_le_self _ hz.1.1⟩
  have hEq₂ : EqOn Q G V₂ := fun z hz ↦ hEq hz
  have hFI : P '' Δ = F '' Δ := (hEq.mono hV₁).image_eq
  have hGI : Q '' Δ = G '' Δ := (hEq₂.mono hV₂).image_eq
  have hD : EqOn (fun t : ℝ ↦ P (t,1-t)) (fun t : ℝ ↦ F (t,1-t)) I :=
    fun t ht ↦ hEq (hChord ht)
  refine ⟨?_,?_,?_,?_⟩
  · rintro f (rfl | rfl)
    · exact replace_chordTriangle_on_open hV hV₁ hEq (hFace F (Or.inl rfl))
    · exact replace_chordTriangle_on_open hO₂ hV₂ hEq₂ (hFace G (Or.inr rfl))
  · rw [hFI,hGI,hImage]
    exact materialChordBandRegion_eq_periodicCollarChordBandRegion e a p q hChord
  · rw [hFI,hGI,hInter,hD.image_eq]
  · intro t ht
    have hRev : 1-t ∈ I := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    have hQ : radialWedgeFlip (t,1-t) ∈ V := hChord hRev
    exact (hEq (hChord hRev)).trans ((hSeam t).trans (hEq hQ).symm)


/-- Every sufficiently short inscribed chord of the actual negative
collar level, and every nondegenerate affine refinement of it, gives
the canonical pair of smooth periodic collar triangles. The normal
and angular charts are obtained from the original collar. -/
public theorem exists_uniform_periodicCollar_refinedChord_triangles
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω} (hn : 1 ≤ n)
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) {R h : ℝ} (hR : 0 < R)
    (hBand : (univ : Set Circle₁) ×ˢ Ioo (-R) R ⊆ e.target)
    (hh : h ∈ Ioo (-R) 0)
    (hAngle : ContDiffOn ℝ n
      (fun y ↦ (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
        (e y).1 : ℂ)) e.source)
    (hHeight : ContDiffOn ℝ n (fun y ↦ (e y).2) e.source)
    (hInverse : ContDiffOn ℝ n (fun z : Plane ↦ e.symm ((z.1 : Circle₁),z.2))
      {z : Plane | ((z.1 : Circle₁),z.2) ∈ e.target}) :
    let γ := fun t : ℝ ↦ e.symm ((t : Circle₁),h)
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ I, ∀ b ∈ I, a < b → b-a < δ →
      ∀ r ∈ I, ∀ s ∈ I, r < s →
        let p := lineMap (γ a) (γ b) r
        let q := lineMap (γ a) (γ b) s
        let P := periodicCollarChordBand e p q
        let Q := P ∘ radialWedgeFlip
        let Δ := standardCoordinateTriangle
        ((∀ f ∈ ({P,Q} : Set (Plane → E)), ∃ U : Set Plane, IsOpen U ∧ Δ ⊆ U ∧
          ContDiffOn ℝ n f U ∧ IsClosedEmbedding (fun z : Δ ↦ f z.val) ∧
          ∀ z ∈ Δ, Injective (fderiv ℝ f z))) ∧
          P '' Δ ∪ Q '' Δ = periodicCollarChordBandRegion e p q ∧
          P '' Δ ∩ Q '' Δ = (fun t : ℝ ↦ P (t,1-t)) '' I ∧
          ∀ t ∈ I, P (1-t,t) = Q (t,1-t) := by
  intro γ
  obtain ⟨δ,hδ,hMesh⟩ :=
    exists_uniform_realPeriodicCollar_chord_mesh hn e hR hBand hh hAngle hHeight hInverse
  have hn0 : n ≠ 0 := by
    intro h
    rw [h] at hn
    norm_num at hn
  refine ⟨δ,hδ,fun a ha b hb hab hShort r hr s hs hrs ↦ ?_⟩
  obtain ⟨c,he,hei,hChord,hLong,hH,hFiber⟩ := hMesh a ha b hb hab hShort
  obtain ⟨hChord',hLong',hH',hFiber'⟩ := materialChordBand_refined_geometric_data
    (realPeriodicCollar e c) (γ a) (γ b) hChord hLong hH hFiber hr hs hrs
  exact periodicCollarChordBand_two_triangles_of_lift hn0 e c _ _ he hei hChord' hLong' hH' hFiber'

end LeanGeometry.Ilmanen1995
