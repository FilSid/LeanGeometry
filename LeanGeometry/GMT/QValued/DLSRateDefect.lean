module

public import LeanGeometry.GMT.QValued.DLSRateAsymptotics
public import LeanGeometry.GMT.QValued.DLSRateCoordinate

/-! # A quantitative Euler equation at a planar branch point

Twice the radial defect on a ball is bounded by
`r² D(r) - α r H(r)`. This primitive avoids differentiating a singular
normalization at zero.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Metric Filter Set Bornology
open scoped Topology
attribute [local instance] matchingMetric

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "𝔹" => (ball (0:Source 2) 1)
local notation "𝒟" => (dlsUnitBall (Source 2))
local notation "X" => Source 2
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "𝓝₊" => 𝓝[>] (0:ℝ)

variable {n Q : ℕ} {α γ R r : ℝ} {x : X} {f g : X → Sym (Source n) Q}
local notation "V" => (Opens.mk (ball x R) isOpen_ball)
local notation "D" => dlsBallEnergy f x
local notation "H" => dlsHeight f x
local notation "I" => dlsFrequency f x
open scoped RealInnerProductSpace
variable {a : X → Fin Q → Source n} {L : X → Fin Q → X →L[ℝ] Source n}
    {w : X → ℝ}
local notation "μB" => volume.restrict (ball x R)

private theorem radial_square {y : X} {u : Fin Q → Source n}
    {M : Fin Q → Source 2 →L[ℝ] Source n}
    (hy : HasApproxQFDerivAt f u M y) (x : X) (c : ℝ) :
    dlsNormalEnergy x y M - 2 * c * dlsNormalPairing x y u M +
      c^2 * matchingDist (f y) (Sym.replicate Q 0)^2 =
      ∑ i, ‖M i (dlsRadialUnit x y) - c • u i‖ ^ 2 := by
  rw [(hasApproxQFDerivAt_iff.mp hy).1,dls_matching_zero_sq,
    dlsNormalEnergy,dlsNormalPairing,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

private theorem surface_square {N P U : Source 2 → ℝ}
    (hN : Integrable (fun θ : S => N (x + r • (θ : X))) σ)
    (hP : Integrable (fun θ : S => P (x + r • (θ : X))) σ)
    (hV : Integrable (fun θ : S => U (x + r • (θ : X))) σ) (c : ℝ) :
    let G := fun θ : S => N (x + r • (θ : X)) - 2*c*P (x + r • (θ : X)) +
      c^2 * U (x + r • (θ : X))
    Integrable G σ ∧
    dlsSurfaceIntegral x r N - 2*c*dlsSurfaceIntegral x r P + c^2*dlsSurfaceIntegral x r U =
      r^(2-1) * ∫ θ, G θ ∂σ := by
  intro G
  have hi := hN.sub (hP.const_mul (2*c))
  refine ⟨hi.add (hV.const_mul (c^2)),?_⟩
  dsimp only [dlsSurfaceIntegral,G]
  simp only [Pi.sub_def] at hi
  rw [integral_add hi (hV.const_mul (c^2)),
    integral_sub hN (hP.const_mul (2*c)),integral_const_mul,integral_const_mul]
  ring


private theorem defect_sphere (hm : IsDirMinimizing V f)
    (hd : ∀ᵐ y ∂μB, HasApproxQFDerivAt f (a y) (L y) y)
    (hw : MemLp w 2 μB)
    (he : ∀ᵐ y ∂μB, w y^2 ≤ ∑ i, ‖L y i (y-x) - α • a y i‖^2) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R),
      2*dlsSurfaceIntegral x r (fun y => w y^2) ≤
      r^2*dlsSurfaceIntegral x r (fun y => dlsSheetEnergy (L y)) -
        4*α*r*D r + 2*α^2*H r := by
  have hb : IsBounded (ball x R) := isBounded_ball
  have hf := hm.sobolev
  let N := fun y => dlsNormalEnergy x y (L y)
  let P := fun y => dlsNormalPairing x y (a y) (L y)
  let U := fun y => matchingDist (f y) (Sym.replicate Q 0) ^ 2
  have hN : IntegrableOn N (ball x R) := integrableOn_dlsNormalEnergy (Ω := V) hb hf hd x
  have hP : IntegrableOn P (ball x R) := integrableOn_dlsNormalPairing (Ω := V) hb hf hd x
  have hV : IntegrableOn U (ball x R) := (hf.probe_memLp _).integrable_sq
  filter_upwards [ae_restrict_mem measurableSet_Ioo,dls_proposition_3_2 hb hm hd (Subset.refl _),
    dls_ae_spheres hd,dls_ae_spheres he,(dls_integrable_spheres hw.integrable_sq).1,
    (dls_integrable_spheres hN).1,(dls_integrable_spheres hP).1,(dls_integrable_spheres hV).1]
    with r hr hs hθ hw' hw'' hn hp hv
  let c := α/r
  let y := fun θ : S => x + r • (θ : X)
  let G := fun θ : S => N (y θ) - 2*c*P (y θ) + c^2*U (y θ)
  obtain ⟨hi,hg⟩ := surface_square (x := x) (N := N) (P := P) (U := U) hn hp hv c
  have hr' := hr.1
  have hle : dlsSurfaceIntegral x r (fun z => w z^2) ≤
      r^2*(dlsSurfaceIntegral x r N - 2*c*D r + c^2*H r) := by
    rw [hs.2,show H r = dlsSurfaceIntegral x r U from rfl,hg,dlsSurfaceIntegral,
      mul_left_comm (r^2) ]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr'.le _)
    rw [← integral_const_mul]
    apply integral_mono_ae hw'' (hi.const_mul (r^2))
    filter_upwards [hθ,hw'] with θ h ht
    have hy : r • dlsRadialUnit x (y θ) = y θ - x := by
      rw [dlsRadialUnit,← dist_eq_norm,show dist (y θ) x = r from dls_dist_polar x hr'.le θ,
        smul_inv_smul₀ hr'.ne']
    refine ht.trans_eq ?_
    change _ = r^2 * G θ
    unfold G N P U
    rw [radial_square h x c,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold y at hy
    conv_rhs =>
      lhs; rw [← Real.norm_of_nonneg hr'.le]
    conv_rhs =>
      rw [← mul_pow,← norm_smul,smul_sub,← map_smul,hy,
        smul_smul,show r*c=α from mul_div_cancel₀ _ hr'.ne']
  have h := hs.1
  norm_num at h
  have hn' : dlsSurfaceIntegral x r (fun y => dlsSheetEnergy (L y)) =
      2 * dlsSurfaceIntegral x r N := by
    apply mul_left_cancel₀ hr'.ne'
    linarith
  rw [hn']
  apply (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  unfold c
  field_simp
  ring


private theorem defect_ball (hm : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (hd : ∀ᵐ y ∂μB, HasApproxQFDerivAt f (a y) (L y) y)
    (hw : MemLp w 2 μB)
    (he : ∀ᵐ y ∂μB, w y^2 ≤ ∑ i, ‖L y i (y-x) - α • a y i‖^2)
    (ha : 0 < α) (hi : ∀ t ∈ Ioo 0 R, α * H t ≤ t * D t) (hr : r ∈ Ioo 0 R) :
    2*(∫ y in ball x r, w y^2) ≤ r^2*D r - α*r*H r := by
  have hR := hr.1.trans hr.2
  let W (s : ℝ) := ∫ y in ball x s, w y^2
  let F (s : ℝ) := s^2*D s - α*s*H s - 2*W s
  obtain ⟨hd₁,hd₂⟩ := dls_ball_energy_ac hm.sobolev hd hR.le (Subset.refl _)
  obtain ⟨hw₁,hw₂⟩ := dls_ball_integral_ac hR.le hw.integrable_sq
  have hh := dls_height_contDiff isBounded_ball hm hc hR (Subset.refl _)
  have hmon : MonotoneOn F (Ioo 0 R) := by
    apply dls_ac_monotone
    · intro s hs t ht
      have hu : uIcc s t ⊆ Ioo 0 R := ordConnected_Ioo.uIcc_subset hs ht
      have hu' := hu.trans (Ioo_subset_Icc_self.trans Icc_subset_uIcc)
      have h1 : ContDiffOn ℝ 1 (fun t : ℝ => t^2) (uIcc s t) := by fun_prop
      have h2 : ContDiffOn ℝ 1 (fun t : ℝ => α*t) (uIcc s t) := by fun_prop
      exact ((h1.absolutelyContinuousOnInterval.mul (hd₁.mono hu')).sub
        (h2.absolutelyContinuousOnInterval.mul (hh.mono hu).absolutelyContinuousOnInterval)).sub
        ((contDiff_const (c := (2:ℝ))).contDiffOn.absolutelyContinuousOnInterval.mul (hw₁.mono hu'))
    filter_upwards [ae_restrict_mem measurableSet_Ioo,hd₂,hw₂,defect_sphere hm hd hw he]
      with t ht htD htW ht'
    have htH := dls_hasDerivAt_height isBounded_ball hm hc (Subset.refl _) ht
    have h₁ : HasDerivAt (fun s : ℝ => s^2) (2*t) t := by
      simpa using! (hasDerivAt_id' t).pow 2
    have h₂ : HasDerivAt (fun s : ℝ => α*s) α t := by
      simpa using (hasDerivAt_id' t).const_mul α
    have h := ((h₁.mul htD).sub (h₂.mul htH)).sub (htW.const_mul 2)
    apply le_trans _ h.deriv.ge
    norm_num only [Nat.cast_ofNat,show (2:ℝ)-1=1 by norm_num]
    have ht₀ := ht.1
    have hpos := mul_nonneg (by positivity : 0 ≤ 2*(1+α)) (sub_nonneg.mpr (hi _ ht))
    have hid : α*t*(1/t*H t+2*D t) = α*H t + 2*α*t*D t := by field_simp
    linarith only [ht',hpos,hid]
  have hlim : Tendsto W 𝓝₊ (𝓝 0) := by
    have hu := hw₁.continuousOn _ (show (0:ℝ) ∈ uIcc 0 R from left_mem_uIcc)
    have hl : Tendsto W 𝓝₊ (𝓝 (W 0)) := hu.mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsGT hR) (Ioo_subset_Icc_self.trans Icc_subset_uIcc))
    simpa only [W,ball_zero,setIntegral_empty] using hl
  have h : -2*0 ≤ F r := by
    apply le_of_tendsto (hlim.const_mul (-2))
    filter_upwards [Ioo_mem_nhdsGT hr.1] with t ht
    have ht' : t ∈ Ioo 0 R := ⟨ht.1,ht.2.trans hr.2⟩
    apply le_trans _ (hmon ht' hr ht.2.le)
    unfold F
    linarith only [mul_le_mul_of_nonneg_left (hi t ht') ht.1.le]
  unfold F W at h
  linarith



variable {C H₀ : ℝ} {φ : Sym (Source n) Q → ℝ}

/-- The scalar dilation defect `w = (y-x)·∇u - αu` is small on every
concentric subdisk. The constant is the same as in (5.6). -/
theorem dls_rate_coordinate [NeZero n] [NeZero Q]
    (hm : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (hD : ∀ r ∈ Ioo 0 R, 0 < D r) (ha : 0 < α)
    (hb : ∀ r ∈ Ioo 0 R, DLSRateBounds f x α γ C H₀ (α*H₀) r)
    (hl : LipschitzWith 1 φ) (hφ : ∀ t : ℝ, 0 ≤ t → ∀ P, φ (dilate t P) = t * φ P) :
    MemLp (φ ∘ f) 2 μB ∧ ∃ (G : Fin 2 → X → ℝ) (w : X → ℝ),
      (∀ j, MemLp (G j) 2 μB) ∧ (∀ j, IsWeakPartial V (φ ∘ f) (G j) j) ∧
      (∀ y, w y = (∑ j, (y-x) j * G j y) - α * φ (f y)) ∧ MemLp w 2 μB ∧
      ∀ r ∈ Ioo 0 R, (∫ y in ball x r, w y^2) ≤ C * (r^(α+1+γ/2))^2 := by
  obtain ⟨a,L,_,_,hd⟩ := dls_memLp_derivative_labels isBounded_ball hm.sobolev
  obtain ⟨hu,G,hG,hdG,he⟩ := dls_weak_coordinate_defect (x:=x) (α:=α) (Ω:=V)
    isBounded_ball hm.sobolev hd hl hφ
  let w (y : X) := (∑ j, (y-x) j * G j y) - α * φ (f y)
  have hw : MemLp w 2 μB := by
    refine MemLp.sub ?_ (hu.const_mul α)
    apply memLp_finsetSum
    intro j _
    have hm' : AEStronglyMeasurable (fun y : X => (y-x) j) μB := by fun_prop
    refine (hG j).of_le_mul (c := R) (hm'.mul (hG j).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (PiLp.norm_apply_le _ _).trans (by rw [← dist_eq_norm]; exact (mem_ball.mp hy).le)
  refine ⟨hu,G,w,hG,hdG,fun _ => rfl,hw,fun r hr => ?_⟩
  have hi (t) (ht : t ∈ Ioo 0 R) : α * H t ≤ t * D t := by
    have hp := dls_height_pos_of_energy isBounded_ball hm hc (Subset.refl _) ht (hD _ ht)
    exact (le_div_iff₀ hp).mp (sub_nonneg.mp (hb _ ht).frequency.1)
  have hh := defect_ball hm hc hd hw he ha hi hr
  have hle : r^2*D r - α*r*H r ≤ C * (r^(α+1+γ/2))^2 := by
    have hr₀ := hr.1
    have ht := (hb r hr).height.1
    have hu' := (hb r hr).energy.2
    apply le_trans _ (le_of_eq (show r^(2*α+2) * (C*r^γ) = C*(r^(α+1+γ/2))^2 by
      rw [mul_left_comm,← Real.rpow_add hr₀,← Real.rpow_mul_natCast hr₀.le]
      push_cast
      ring_nf))
    have hp := Real.rpow_pos_of_pos hr₀ (2*α+2)
    apply (div_le_iff₀' hp).mp
    rw [show r^(2*α+2) = r^(2*α)*r^2 by rw [Real.rpow_add hr₀,Real.rpow_two]]
    rw [Real.rpow_add_one hr₀.ne'] at ht
    have ht' := mul_nonneg ha.le ht
    have hu'' : (r^2 * D r - α*r*H r)/(r^(2*α)*r^2) =
        D r / r^(2*α) - α*(H r / (r^(2*α)*r)) := by field_simp
    rw [hu'']
    linarith only [ht',hu']
  linarith only [hh,hle,show 0 ≤ (∫ y in ball x r, w y^2) from
    integral_nonneg (fun _ => sq_nonneg _)]

end LeanGeometry.QValued
