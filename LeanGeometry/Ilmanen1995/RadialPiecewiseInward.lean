module

public import LeanGeometry.Ilmanen1995.NativeInternalHalfPlaneCharts
import all LeanGeometry.Ilmanen1995.FiniteRadialSlitPatches
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Straight slit banks as signed graphs in one inward direction -/

namespace LeanGeometry.Ilmanen1995

open Function Metric Set Topology

local notation "π" => Real.pi

/-- The actual angular bisector of the selected bank. For a reflex
sector this is the bisector in the same ordered phase interval. -/
@[expose] public noncomputable def slitBankBisector (base : Circle) (a b : ℝ) : Circle :=
  slitRayDirection base (((a + b) / 2 : ℝ) : AddCircle (1 : ℝ))

/-- The signed height of a point in the fixed inward direction of a
straight slit bank, with both sides expressed in the same coordinates. -/
@[expose] public noncomputable def slitBankHeight (θ : ℝ) (w : ℂ) : ℝ :=
  w.re - (Real.cos θ / Real.sin θ) * |w.im|

/-- In bisector coordinates the rays form the graph of the cotangent
slope times the absolute horizontal coordinate. Raising the second
coordinate translates in the fixed inward direction. -/
public noncomputable def slitBankGraphProduct (θ : ℝ) : (ℝ × ℝ) ≃ₜ ℂ where
  toFun z := Complex.ofReal (Real.cos θ / Real.sin θ * |z.1| + z.2) +
    Complex.ofReal z.1 * Complex.I
  invFun w := (w.im,slitBankHeight θ w)
  left_inv z := by
    apply Prod.ext
    · simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
        Complex.I_im,mul_one,zero_mul,add_zero,zero_add]
    · simp only [slitBankHeight,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
        Complex.I_im,mul_one,add_zero,zero_add,Complex.add_re,Complex.mul_re,Complex.I_re,
        mul_zero,sub_zero,add_sub_cancel_left]
  right_inv w := by
    apply Complex.ext
    · simp only [slitBankHeight,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero,add_sub_cancel]
    · simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
        Complex.I_im,mul_one,zero_mul,add_zero,zero_add]
  continuous_toFun := by fun_prop
  continuous_invFun := Complex.continuous_im.prodMk
    (Complex.continuous_re.sub (continuous_const.mul Complex.continuous_im.abs))

/-- The graph product has two smooth branches up to and including the
common line. The regularity holds for every finite smoothness order. -/
public theorem slitBankGraphProduct_contDiffOn (θ : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (slitBankGraphProduct θ) {z | 0 ≤ z.1} ∧
      ContDiffOn ℝ n (slitBankGraphProduct θ) {z | z.1 ≤ 0} := by
  have hX : ContDiff ℝ n (Prod.fst : ℝ × ℝ → ℝ) := contDiff_fst
  have hY : ContDiff ℝ n (Prod.snd : ℝ × ℝ → ℝ) := contDiff_snd
  have hc : ContDiff ℝ n (fun _ : ℝ × ℝ ↦ Real.cos θ / Real.sin θ) := contDiff_const
  have hPos : ContDiff ℝ n (fun z : ℝ × ℝ ↦
    Complex.ofReal (Real.cos θ / Real.sin θ * z.1 + z.2) +
      Complex.ofReal z.1 * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp ((hc.mul hX).add hY)).add
      ((Complex.ofRealCLM.contDiff.comp hX).mul contDiff_const)
  have hNeg : ContDiff ℝ n (fun z : ℝ × ℝ ↦
    Complex.ofReal (Real.cos θ / Real.sin θ * (-z.1) + z.2) +
      Complex.ofReal z.1 * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp ((hc.mul hX.neg).add hY)).add
      ((Complex.ofRealCLM.contDiff.comp hX).mul contDiff_const)
  refine ⟨hPos.contDiffOn.congr ?_,hNeg.contDiffOn.congr ?_⟩
  · intro z hz
    change 0 ≤ z.1 at hz
    change Complex.ofReal (Real.cos θ / Real.sin θ * |z.1| + z.2) + _ =
      Complex.ofReal (Real.cos θ / Real.sin θ * z.1 + z.2) + _
    rw [abs_of_nonneg hz]
  · intro z hz
    change z.1 ≤ 0 at hz
    change Complex.ofReal (Real.cos θ / Real.sin θ * |z.1| + z.2) + _ =
      Complex.ofReal (Real.cos θ / Real.sin θ * (-z.1) + z.2) + _
    rw [abs_of_nonpos hz]

/-- Changing only the height coordinate is precisely translation in
the fixed real direction. -/
public theorem slitBankGraphProduct_add_height (θ : ℝ) (u v s : ℝ) :
    slitBankGraphProduct θ (u,v+s) = slitBankGraphProduct θ (u,v) + s := by
  change ((Real.cos θ / Real.sin θ * |u| + (v+s) : ℝ) : ℂ) + (u : ℂ) * Complex.I =
    ((Real.cos θ / Real.sin θ * |u| + v : ℝ) : ℂ) + (u : ℂ) * Complex.I + s
  push_cast
  ring

private theorem slitRayDirection_recenter (base : Circle) (a b t : ℝ) :
    slitRayDirection base (t : AddCircle (1 : ℝ)) =
      slitBankBisector base a b * Circle.exp (2 * π * (t - (a+b)/2)) := by
  change base * AddCircle.homeomorphCircle one_ne_zero (t : AddCircle (1 : ℝ)) =
    (base * AddCircle.homeomorphCircle one_ne_zero (((a+b)/2 : ℝ) : AddCircle (1 : ℝ))) * _
  simp only [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,div_one]
  rw [mul_assoc base (Circle.exp _) (Circle.exp _),← Circle.exp_add]
  congr 2
  ring

private theorem slitRadius_norm (ρ : ℝ) (w : Circle) (hρ : 0 ≤ ρ) :
    ‖ρ • (w : ℂ)‖ = ρ := by simp [Real.norm_eq_abs,abs_of_nonneg hρ]

private theorem arg_smul_circleExp {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Ioc (-π) π) :
    (ρ • (Circle.exp θ : ℂ)).arg = θ := by
  rw [Complex.real_smul,Circle.coe_exp,Complex.arg_real_mul _ hρ,Complex.arg_exp_mul_I,
    toIocMod_eq_self]
  simpa only [show -π + 2 * π = π by ring] using hθ

private theorem sin_sub_abs_arg (θ : ℝ) (w : ℂ) :
    ‖w‖ * Real.sin (θ - |w.arg|) =
      Real.sin θ * w.re - Real.cos θ * |w.im| := by
  have hIm : ‖w‖ * Real.sin |w.arg| = |w.im| := by
    rw [← Real.abs_sin_eq_sin_abs_of_abs_le_pi (Complex.abs_arg_le_pi _),
      ← abs_of_nonneg (norm_nonneg w),← abs_mul,Complex.norm_mul_sin_arg]
  rw [Real.sin_sub,Real.cos_abs,mul_sub]
  congr 1
  · calc
      _ = Real.sin θ * (‖w‖ * Real.cos w.arg) := by ring
      _ = _ := by rw [Complex.norm_mul_cos_arg]
  · calc
      _ = Real.cos θ * (‖w‖ * Real.sin |w.arg|) := by ring
      _ = _ := by rw [hIm]

private theorem slitBankHeight_sign_of_arg {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < π)
    {w : ℂ} (hw : w ≠ 0) :
    (0 < slitBankHeight θ w ↔ |w.arg| < θ) ∧
      (0 ≤ slitBankHeight θ w ↔ |w.arg| ≤ θ) := by
  have hSin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  have hNorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hLow : -π < θ - |w.arg| := by linarith [Complex.abs_arg_le_pi w]
  have hHigh : θ - |w.arg| < π := by linarith [abs_nonneg w.arg]
  have hMul : Real.sin θ * slitBankHeight θ w = ‖w‖ * Real.sin (θ - |w.arg|) := by
    rw [sin_sub_abs_arg,slitBankHeight]
    field_simp [hSin.ne']
  constructor
  · rw [← mul_pos_iff_of_pos_left hSin,hMul,mul_pos_iff_of_pos_left hNorm]
    constructor
    · intro h
      contrapose! h
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr h) hLow.le
    · intro h
      exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) hHigh
  · rw [← mul_nonneg_iff_of_pos_left hSin,hMul,mul_nonneg_iff_of_pos_left hNorm]
    constructor
    · intro h
      contrapose! h
      exact Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr h) hLow
    · intro h
      exact Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h) hHigh.le

/-- In the actual material coordinates, rotate the graph product back
to the selected angular bisector. -/
public noncomputable def slitBankInwardProduct (base : Circle) (a b : ℝ) :
    (ℝ × ℝ) ≃ₜ ℂ :=
  (slitBankGraphProduct (π * (b-a))).trans
    (Homeomorph.mulLeft₀ (slitBankBisector base a b : ℂ)
      (slitBankBisector base a b).coe_ne_zero)

local notation "normal(" base "," a "," b "," z ")" =>
  (((slitBankBisector base a b)⁻¹ : Circle) : ℂ) * z

private theorem norm_slitBankNormal (base : Circle) (a b : ℝ) (z : ℂ) :
    ‖normal(base,a,b,z)‖ = ‖z‖ := by rw [norm_mul,Circle.norm_coe,one_mul]

private theorem normal_smul_slitRayDirection (base : Circle) (a b ρ t : ℝ) :
    normal(base,a,b,ρ • ((slitRayDirection base (t : AddCircle (1 : ℝ)) : Circle) : ℂ)) =
      ρ • (Circle.exp (2 * π * (t - (a+b)/2)) : ℂ) := by
  rw [slitRayDirection_recenter base a b t, mul_smul_comm]
  congr 1
  rw [← Circle.coe_mul,← mul_assoc,inv_mul_cancel,one_mul]

private theorem normal_ne_zero (base : Circle) (a b : ℝ) {z : ℂ} (hz : z ≠ 0) :
    normal(base,a,b,z) ≠ 0 := mul_ne_zero ((slitBankBisector base a b)⁻¹).coe_ne_zero hz

private theorem slitBankPhase_abs_iff {a b t : ℝ} :
    (|2 * π * (t - (a+b)/2)| < π * (b-a) ↔ t ∈ Ioo a b) ∧
      (|2 * π * (t - (a+b)/2)| ≤ π * (b-a) ↔ t ∈ Icc a b) := by
  have h₁ : 2 * π * (t - (a+b)/2) = π * (2*t-a-b) := by ring
  rw [h₁,abs_mul,abs_of_pos Real.pi_pos,mul_lt_mul_iff_of_pos_left Real.pi_pos,
    mul_le_mul_iff_of_pos_left Real.pi_pos,abs_lt,abs_le]
  constructor
  · exact ⟨fun h ↦ ⟨by linarith [h.1],by linarith [h.2]⟩,
      fun h ↦ ⟨by linarith [h.1],by linarith [h.2]⟩⟩
  · exact ⟨fun h ↦ ⟨by linarith [h.1],by linarith [h.2]⟩,
      fun h ↦ ⟨by linarith [h.1],by linarith [h.2]⟩⟩

private theorem norm_smul_angle (base : Circle) (a b : ℝ) (z : ℂ) :
    ‖z‖ • (Circle.exp (normal(base,a,b,z)).arg : ℂ) = normal(base,a,b,z) := by
  rw [← norm_slitBankNormal base a b z,Complex.real_smul,Circle.coe_exp]
  exact Complex.norm_mul_exp_arg_mul_I _

private theorem radialOpen_iff_sign_height (base : Circle) {r a b : ℝ}
    (hab : a < b) (hWidth : b-a < 1) (z : ℂ) :
    z ∈ slitOpenRadialSector base r a b ↔
      ‖z‖ < r ∧ 0 < slitBankHeight (π * (b-a)) (normal(base,a,b,z)) := by
  let θ := π * (b-a)
  have hθ : 0 < θ := mul_pos Real.pi_pos (sub_pos.mpr hab)
  have hθπ : θ < π := by simpa only [mul_one] using mul_lt_mul_of_pos_left hWidth Real.pi_pos
  constructor
  · rintro ⟨⟨ρ,t⟩,⟨hρ,ht⟩,rfl⟩
    change ‖ρ • ((slitRayDirection base (t : AddCircle (1 : ℝ)) : Circle) : ℂ)‖ < r ∧
      0 < slitBankHeight θ (normal(base,a,b,ρ • ((slitRayDirection base (t : AddCircle (1 : ℝ)) : Circle) : ℂ)))
    rw [slitRadius_norm _ _ hρ.1.le,normal_smul_slitRayDirection]
    refine ⟨hρ.2,?_⟩
    have hmt := (slitBankPhase_abs_iff (a:=a) (b:=b) (t:=t)).1.mpr ht
    have hArg : 2 * π * (t - (a+b)/2) ∈ Ioc (-π) π := by
      have hh := abs_lt.mp (hmt.trans hθπ)
      exact ⟨hh.1,hh.2.le⟩
    have hNZ : ρ • (Circle.exp (2 * π * (t - (a+b)/2)) : ℂ) ≠ (0 : ℂ) :=
      smul_ne_zero hρ.1.ne' (Circle.exp _).coe_ne_zero
    apply (slitBankHeight_sign_of_arg hθ hθπ hNZ).1.mpr
    rw [arg_smul_circleExp hρ.1 hArg]
    exact hmt
  · rintro ⟨hr,hz⟩
    have hNZ : z ≠ 0 := by
      intro h
      simp [h,slitBankHeight] at hz
    let φ := (normal(base,a,b,z)).arg
    let t := φ / (2*π) + (a+b)/2
    have htEq : 2 * π * (t - (a+b)/2) = φ := by
      dsimp [t]
      field_simp [Real.pi_ne_zero]
      ring
    have ht : t ∈ Ioo a b := (slitBankPhase_abs_iff (t:=t)).1.mp (htEq.symm ▸
      (slitBankHeight_sign_of_arg hθ hθπ (normal_ne_zero base a b hNZ)).1.mp hz)
    refine ⟨(‖z‖,t),⟨⟨norm_pos_iff.mpr hNZ,hr⟩,ht⟩,?_⟩
    apply mul_left_cancel₀ ((slitBankBisector base a b)⁻¹).coe_ne_zero
    rw [normal_smul_slitRayDirection,htEq,norm_smul_angle]

private theorem radialClosed_iff_sign_height (base : Circle) {r a b : ℝ}
    (hab : a < b) (hWidth : b-a < 1) (z : ℂ) :
    z ∈ slitClosedRadialSector base r a b ↔
      ‖z‖ ≤ r ∧ 0 ≤ slitBankHeight (π * (b-a)) (normal(base,a,b,z)) := by
  let θ := π * (b-a)
  have hθ : 0 < θ := mul_pos Real.pi_pos (sub_pos.mpr hab)
  have hθπ : θ < π := by simpa only [mul_one] using mul_lt_mul_of_pos_left hWidth Real.pi_pos
  constructor
  · rintro ⟨⟨ρ,t⟩,⟨hρ,s,hs,rfl⟩,rfl⟩
    change ‖ρ • ((slitRayDirection base (s : AddCircle (1 : ℝ)) : Circle) : ℂ)‖ ≤ r ∧
      0 ≤ slitBankHeight θ (normal(base,a,b,ρ • ((slitRayDirection base (s : AddCircle (1 : ℝ)) : Circle) : ℂ)))
    rw [slitRadius_norm _ _ hρ.1,normal_smul_slitRayDirection]
    refine ⟨hρ.2,?_⟩
    rcases eq_or_lt_of_le hρ.1 with hZero | hPos
    · change 0 = ρ at hZero
      subst ρ
      simp [slitBankHeight]
    · have hms := (slitBankPhase_abs_iff (a:=a) (b:=b) (t:=s)).2.mpr hs
      have hArg : 2 * π * (s - (a+b)/2) ∈ Ioc (-π) π := by
        have hh := abs_lt.mp (hms.trans_lt hθπ)
        exact ⟨hh.1,hh.2.le⟩
      have hNZ : ρ • (Circle.exp (2 * π * (s - (a+b)/2)) : ℂ) ≠ (0 : ℂ) :=
        smul_ne_zero hPos.ne' (Circle.exp _).coe_ne_zero
      apply (slitBankHeight_sign_of_arg hθ hθπ hNZ).2.mpr
      rw [arg_smul_circleExp hPos hArg]
      exact hms
  · rintro ⟨hr,hz⟩
    by_cases hNZ : z = 0
    · subst z
      exact ⟨(0,(a : AddCircle (1 : ℝ))),⟨⟨le_rfl,by simpa using hr⟩,
        a,⟨le_rfl,hab.le⟩,rfl⟩,zero_smul _ _⟩
    · let φ := (normal(base,a,b,z)).arg
      let t := φ / (2*π) + (a+b)/2
      have htEq : 2 * π * (t - (a+b)/2) = φ := by
        dsimp [t]
        field_simp [Real.pi_ne_zero]
        ring
      have ht : t ∈ Icc a b := (slitBankPhase_abs_iff (t:=t)).2.mp (htEq.symm ▸
        (slitBankHeight_sign_of_arg hθ hθπ (normal_ne_zero base a b hNZ)).2.mp hz)
      refine ⟨(‖z‖,(t : AddCircle (1 : ℝ))),⟨⟨norm_nonneg _,hr⟩,t,ht,rfl⟩,?_⟩
      apply mul_left_cancel₀ ((slitBankBisector base a b)⁻¹).coe_ne_zero
      rw [normal_smul_slitRayDirection,htEq,norm_smul_angle]

private theorem slitBankHeight_product (θ : ℝ) (w : ℝ × ℝ) :
    slitBankHeight θ (slitBankGraphProduct θ w) = w.2 :=
  congrArg Prod.snd ((slitBankGraphProduct θ).symm_apply_apply w)

/-- The positive, zero, and negative heights are decided by the same
graph for either orientation and for both convex and reflex banks.
Within the radius, strict height selects the open bank, and weak height
selects its physical closure. -/
public theorem slitBankInwardProduct_sector_iff (base : Circle) {r a b : ℝ}
    (hab : a < b) (hWidth : b-a < 1) (w : ℝ × ℝ) :
    let z := slitBankInwardProduct base a b w
    (z ∈ slitOpenRadialSector base r a b ↔ ‖z‖ < r ∧ 0 < w.2) ∧
      (z ∈ slitClosedRadialSector base r a b ↔ ‖z‖ ≤ r ∧ 0 ≤ w.2) := by
  intro z
  have he : normal(base,a,b,z) = slitBankGraphProduct (π * (b-a)) w := by
    change (((slitBankBisector base a b)⁻¹ : Circle) : ℂ) *
        ((slitBankBisector base a b : ℂ) * slitBankGraphProduct (π * (b-a)) w) = _
    rw [← mul_assoc,← Circle.coe_mul,inv_mul_cancel]
    simp
  rw [radialOpen_iff_sign_height base hab hWidth,radialClosed_iff_sign_height base hab hWidth,
    he,slitBankHeight_product]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- The tip of the material corner is the origin of the graph product. -/
@[simp] public theorem slitBankInwardProduct_zero (base : Circle) (a b : ℝ) :
    slitBankInwardProduct base a b 0 = 0 := by
  change (slitBankBisector base a b : ℂ) *
    (Complex.ofReal (Real.cos (π*(b-a)) / Real.sin (π*(b-a)) * |(0 : ℝ)| + 0) +
      Complex.ofReal (0 : ℝ) * Complex.I) = 0
  simp

/-- Translating in the common material bisector direction increases
height while leaving the horizontal graph coordinate unchanged. -/
public theorem slitBankInwardProduct_add_height (base : Circle) (a b u v s : ℝ) :
    slitBankInwardProduct base a b (u,v+s) =
      slitBankInwardProduct base a b (u,v) + s • (slitBankBisector base a b : ℂ) := by
  change (slitBankBisector base a b : ℂ) * slitBankGraphProduct (π * (b-a)) (u,v+s) =
    (slitBankBisector base a b : ℂ) * slitBankGraphProduct (π * (b-a)) (u,v) + _
  rw [slitBankGraphProduct_add_height,mul_add,Complex.real_smul,mul_comm (s : ℂ)]

/-- The rotated product inherits smoothness on each true graph branch,
in the physical complex chart used to draw the straight material slits. -/
public theorem slitBankInwardProduct_contDiffOn (base : Circle) (a b : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (slitBankInwardProduct base a b) {z | 0 ≤ z.1} ∧
      ContDiffOn ℝ n (slitBankInwardProduct base a b) {z | z.1 ≤ 0} := by
  obtain ⟨hPos,hNeg⟩ := slitBankGraphProduct_contDiffOn (π * (b-a)) n
  exact ⟨contDiffOn_const.mul hPos,contDiffOn_const.mul hNeg⟩

/-- The actual cotangent graph is Lipschitz on both branches together,
including at the corner. -/
public theorem slitBankGraph_lipschitz (θ : ℝ) :
    LipschitzWith ‖Real.cos θ / Real.sin θ‖₊
      (fun u : ℝ ↦ (Real.cos θ / Real.sin θ) * |u|) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,← mul_sub,norm_mul,Real.norm_eq_abs,dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) (abs_nonneg _)

/-- The fixed inward vector gives a strictly positive signed height
change even after a tangential perturbation dominated by the graph's
Lipschitz constant. This estimates actual bisector coordinates. -/
public theorem slitBankHeight_increase (θ : ℝ) (w v : ℂ) :
    slitBankHeight θ w + (v.re - |Real.cos θ / Real.sin θ| * |v.im|) ≤
      slitBankHeight θ (w+v) := by
  have h := (slitBankGraph_lipschitz θ).dist_le_mul (w.im+v.im) w.im
  simp only [Real.dist_eq,add_sub_cancel_left,coe_nnnorm,Real.norm_eq_abs] at h
  have h' := (abs_le.mp h).2
  simp only [slitBankHeight,Complex.add_re,Complex.add_im]
  linarith

section MaterialBank

variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : Set M} {x : M} {m : ℕ}

/-- Read the elementary graph product directly in the true radial
material chart. The two graph branches are the physical frontier of the
selected shore. The negative product coordinates lie outside its closure,
even when they lie on a different material bank. -/
public theorem MaterialSlitRadialBankBasis.inwardProduct_bank_readout
    (B : MaterialSlitRadialBankBasis A x m) (i : Fin m)
    (hWidth : B.nodes i.succ - B.nodes i.castSucc < 1)
    {r : ℝ} (hr : 0 < r) (hrR : r ≤ B.radius) (w : ℝ × ℝ)
    (hw : ‖slitBankInwardProduct B.base (B.nodes i.castSucc) (B.nodes i.succ) w‖ < r) :
    let y := B.chart (slitBankInwardProduct B.base (B.nodes i.castSucc) (B.nodes i.succ) w)
    (y ∈ B.bank r i ↔ 0 < w.2) ∧
      (y ∈ closure (B.bank r i) ↔ 0 ≤ w.2) ∧
      (y ∈ frontier (B.bank r i) ↔ w.2 = 0) := by
  intro y
  let z := slitBankInwardProduct B.base (B.nodes i.castSucc) (B.nodes i.succ) w
  have hB : closedBall (0 : ℂ) r ⊆ B.chart.source := (closedBall_subset_closedBall hrR).trans B.source
  have hz : z ∈ B.chart.source := hB (by
    rw [mem_closedBall,dist_zero_right]
    exact hw.le)
  have hOpenSource : slitOpenRadialSector B.base r (B.nodes i.castSucc) (B.nodes i.succ) ⊆
      B.chart.source := (slitOpenRadialSector_subset_ball _ _ _ _).trans (ball_subset_closedBall.trans hB)
  have hClosedSource : slitClosedRadialSector B.base r (B.nodes i.castSucc) (B.nodes i.succ) ⊆
      B.chart.source := (slitClosedRadialSector_subset_closedBall _ _ _ _).trans hB
  have hOpen : y ∈ B.bank r i ↔ 0 < w.2 := by
    change B.chart z ∈ B.chart '' _ ↔ _
    rw [B.chart.injOn.mem_image_iff hOpenSource hz,
      (slitBankInwardProduct_sector_iff B.base (B.strictMono_nodes Fin.castSucc_lt_succ) hWidth w).1,
      and_iff_right hw]
  have hClosed : y ∈ closure (B.bank r i) ↔ 0 ≤ w.2 := by
    rw [B.closure_bank hr hrR i]
    change B.chart z ∈ B.chart '' _ ↔ _
    rw [B.chart.injOn.mem_image_iff hClosedSource hz,
      (slitBankInwardProduct_sector_iff B.base (B.strictMono_nodes Fin.castSucc_lt_succ) hWidth w).2,
      and_iff_right hw.le]
  refine ⟨hOpen,hClosed,?_⟩
  have hBankOpen : IsOpen (B.bank r i) := (B.localBanks hr hrR).open_bank i
  rw [hBankOpen.frontier_eq]
  change y ∈ closure (B.bank r i) ∧ y ∉ B.bank r i ↔ _
  rw [hClosed,hOpen,not_lt]
  exact ⟨fun h ↦ le_antisymm h.2 h.1,fun h ↦ h ▸ ⟨le_rfl,le_rfl⟩⟩

end MaterialBank

end LeanGeometry.Ilmanen1995
