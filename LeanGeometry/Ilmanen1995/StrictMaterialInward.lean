module

public import LeanGeometry.Ilmanen1995.PhysicalBoundaryGraph
import LeanGeometry.Ilmanen1995.PhysicalInwardDirectionField
import Mathlib.Tactic.Linarith

/-! # Strict inward displacements on the cut-open surface -/

namespace LeanGeometry.Ilmanen1995

open Set Function Filter Metric Topology
open scoped NNReal

variable {X : Type*} [TopologicalSpace X] {p : X → ℂ} {V : Set X} {x : X}

/-- A strict inward direction at one visit. The translated points must
lift into every nominated neighborhood of that very visit, at a
uniform positive tolerance for both starting points and directions. -/
public def IsStrictMaterialInward (p : X → ℂ) (V : Set X) (x : X) (v : ℂ) : Prop :=
  ∀ T : Set X, IsOpen T → x ∈ T →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      ∀ y ∈ U, ∀ w ∈ ball v ε, ∀ t ∈ Ioo 0 δ,
        ∃ q ∈ T ∩ V, p q = p y + t • w

/-- A strict displacement to one neighborhood can be preceded by a
second strict displacement whose target is the first one's start set. -/
public theorem IsStrictMaterialInward.add {v w : ℂ}
    (hv : IsStrictMaterialInward p V x v) (hw : IsStrictMaterialInward p V x w) :
    IsStrictMaterialInward p V x (v + w) := by
  intro T hT hx
  obtain ⟨U, hU, hxU, δ, ε, hδ, hε, hstep⟩ := hv T hT hx
  obtain ⟨W, hW, hxW, δ', ε', hδ', hε', hstep'⟩ := hw U hU hxU
  refine ⟨W, hW, hxW, min δ δ', ε, lt_min hδ hδ', hε, ?_⟩
  intro y hy u hu t ht
  obtain ⟨q, hq, hpq⟩ := hstep' y hy w (mem_ball_self hε')
    t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  have hu' : u - w ∈ ball v ε := by
    simpa [mem_ball, dist_eq_norm, sub_sub, add_comm v w] using hu
  obtain ⟨z, hz, hpz⟩ := hstep q hq.1 (u - w) hu'
    t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  refine ⟨z, hz, ?_⟩
  rw [hpz, hpq, add_assoc, ← smul_add]
  simp

/-- Positive scaling preserves the strict inward tolerance. -/
public theorem IsStrictMaterialInward.smul {v : ℂ} {a : ℝ}
    (hv : IsStrictMaterialInward p V x v) (ha : 0 < a) :
    IsStrictMaterialInward p V x (a • v) := by
  intro T hT hx
  obtain ⟨U, hU, hxU, δ, ε, hδ, hε, hstep⟩ := hv T hT hx
  refine ⟨U, hU, hxU, δ / a, a * ε, div_pos hδ ha, mul_pos ha hε, ?_⟩
  intro y hy w hw t ht
  have heq : a⁻¹ • (a • v) = v := by rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  have hw' : a⁻¹ • w ∈ ball v ε := by
    rw [mem_ball, dist_eq_norm, ← heq, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ha), inv_mul_eq_div]
    exact (div_lt_iff₀ ha).2 (by simpa [mem_ball, dist_eq_norm, mul_comm] using hw)
  have ht' : t * a ∈ Ioo 0 δ := ⟨mul_pos ht.1 ha, (lt_div_iff₀ ha).1 ht.2⟩
  obtain ⟨q, hq, he⟩ := hstep y hy (a⁻¹ • w) hw' (t * a) ht'
  refine ⟨q, hq, ?_⟩
  rwa [smul_smul, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one] at he

/-- In a physical graph chart the upward direction works on the entire
visit patch, with a uniform angular margin in the common plane. -/
public theorem PhysicalBoundaryGraph.strictMaterialInward_vertical
    (G : PhysicalBoundaryGraph p V x) {y : X} (hy : y ∈ G.patch) :
    IsStrictMaterialInward p V y (G.linear (0, 1)) := by
  obtain ⟨L,hL⟩ := G.height_lipschitz
  intro T hT hyT
  let H := G.coord
  let D := G.window ∩ {z : ℝ × ℝ | G.height z.1 ≤ z.2}
  let z₀ := H.symm ⟨y,hy⟩
  have hHy : (H z₀).val = y := congrArg Subtype.val (H.apply_symm_apply _)
  have hSet : IsOpen (H ⁻¹' (Subtype.val ⁻¹' T : Set G.patch)) :=
    (hT.preimage continuous_subtype_val).preimage H.continuous
  obtain ⟨A,hA,hAE⟩ := isOpen_induced_iff.mp hSet
  have hzA : z₀.val ∈ A := by
    change z₀ ∈ Subtype.val ⁻¹' A
    rw [hAE]
    change (H z₀).val ∈ T
    rwa [hHy]
  obtain ⟨r,hr,hrA⟩ := Metric.mem_nhds_iff.mp
    ((G.window_open.inter hA).mem_nhds ⟨z₀.property.1, hzA⟩)
  let test (w : ℂ) : Prop :=
    (L : ℝ) * |(G.linear.symm w).1| < (G.linear.symm w).2 ∧ ‖G.linear.symm w‖ < 2
  have htestOpen : IsOpen {w | test w} :=
    (isOpen_lt (continuous_const.mul G.linear.symm.continuous.fst.abs)
      G.linear.symm.continuous.snd).inter
      (isOpen_lt G.linear.symm.continuous.norm continuous_const)
  have htestVert : G.linear (0,1) ∈ {w | test w} := by
    simp [test, Prod.norm_def]
  obtain ⟨ε,hε,hεtest⟩ := Metric.mem_nhds_iff.mp (htestOpen.mem_nhds htestVert)
  let O : Set D := Subtype.val ⁻¹' ball z₀.val (r/2)
  let U : Set X := Subtype.val '' (H '' O)
  have hOU : IsOpen U := G.patch_open.isOpenEmbedding_subtypeVal.isOpenMap _
    (H.isOpenMap _ (isOpen_ball.preimage continuous_subtype_val))
  have hyU : y ∈ U := ⟨H z₀,⟨z₀,mem_ball_self (half_pos hr),rfl⟩,hHy⟩
  refine ⟨U,hOU,hyU,r/4,ε,by positivity,hε,?_⟩
  rintro y' ⟨_,⟨z,hz,rfl⟩,rfl⟩ w hw t ht
  change dist z.val z₀.val < r/2 at hz
  have htNorm : ‖t • G.linear.symm w‖ < r/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
    exact (mul_lt_mul_of_pos_left (hεtest hw).2 ht.1).trans (by linarith [ht.2])
  let z' : ℝ × ℝ := z.val + t • G.linear.symm w
  have hzDist : dist z' z.val = ‖t • G.linear.symm w‖ := by
    rw [dist_eq_norm]
    simp [z']
  have hz' : z' ∈ ball z₀.val r := by
    exact (dist_triangle z' z.val z₀.val).trans_lt (by rw [hzDist]; linarith)
  have hZW := (hrA hz').1
  have hUpper : G.height z'.1 < z'.2 := by
    have hφ := hL.dist_le_mul _ (G.window_x hZW) _ (G.window_x z.property.1)
    rw [Real.dist_eq, Real.dist_eq] at hφ
    have hxEq : z'.1 - z.val.1 = t * (G.linear.symm w).1 := by
      change z.val.1 + t * (G.linear.symm w).1 - z.val.1 = _
      ring
    rw [hxEq, abs_mul, abs_of_pos ht.1] at hφ
    have hStep : t * ((L : ℝ) * |(G.linear.symm w).1|) <
        t * (G.linear.symm w).2 := mul_lt_mul_of_pos_left (hεtest hw).1 ht.1
    change G.height z'.1 < z.val.2 + t * (G.linear.symm w).2
    have hStart := z.property.2
    change G.height z.val.1 ≤ z.val.2 at hStart
    nlinarith only [le_abs_self (G.height z'.1 - G.height z.val.1), hφ, hStep, hStart]
  let zQ : D := ⟨z',hZW,hUpper.le⟩
  refine ⟨(H zQ).val,⟨?_, (G.side zQ).2 hUpper⟩,?_⟩
  · have hzA : zQ.val ∈ A := (hrA hz').2
    change zQ ∈ Subtype.val ⁻¹' A at hzA
    rw [hAE] at hzA
    exact hzA
  · rw [G.read zQ, G.read z]
    change p x + G.linear (z.val + t • G.linear.symm w) = p x + G.linear z.val + t • w
    rw [map_add, map_smul, G.linear.apply_symm_apply, add_assoc]

/-- The intrinsic tolerance forces a quantitative transverse secant bound.
This also works at reflex corners, where the graph is concave. -/
public theorem PhysicalBoundaryGraph.exists_transverse_secant_of_strictMaterialInward
    (G : PhysicalBoundaryGraph p V x) {v : ℂ} (hv : IsStrictMaterialInward p V x v) :
    ∃ d η : ℝ, 0 < d ∧ d < G.r ∧ 0 < η ∧
      ∀ ⦃u w : ℝ⦄, u ∈ Ioo (-d) d → w ∈ Ioo (-d) d → u < w →
        η * (w-u) ≤ (G.linear.symm v).2 * (w-u) -
          (G.linear.symm v).1 * (G.height w-G.height u) := by
  obtain ⟨U,hU,hUx,δ,ε,hδ,hε,hstep⟩ := hv G.patch G.patch_open G.center_mem
  let D := G.window ∩ {z : ℝ × ℝ | G.height z.1 ≤ z.2}
  let H := G.coord
  let A : Set D := H ⁻¹' (Subtype.val ⁻¹' U : Set G.patch)
  obtain ⟨J,hJ,hJA⟩ := isOpen_induced_iff.mp
    ((hU.preimage continuous_subtype_val).preimage H.continuous : IsOpen A)
  let bdy (t : ℝ) : ℝ × ℝ := (t,G.height t)
  have hb₀ : bdy 0 = 0 := Prod.ext rfl G.height_zero
  have hJ₀ : (0 : ℝ × ℝ) ∈ J := by
    let z : D := ⟨0,G.window_zero,by change G.height 0 ≤ 0; rw [G.height_zero]⟩
    have hz : z ∈ A := by
      change (G.coord z).val ∈ U
      rw [show (G.coord z).val = x from G.coord_zero]
      exact hUx
    change z ∈ Subtype.val ⁻¹' J
    rwa [hJA]
  obtain ⟨L,hL⟩ := G.height_lipschitz
  have hI : Ioo (-G.r) G.r ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (neg_lt_zero.mpr G.r_pos) G.r_pos
  have hC : ContinuousAt bdy 0 :=
    continuousAt_id.prodMk (hL.continuousOn.continuousAt hI)
  obtain ⟨d₀,hd₀,hdInside⟩ := Metric.mem_nhds_iff.mp
    (hC.preimage_mem_nhds (show G.window ∩ J ∈ 𝓝 (bdy 0) by
      rw [hb₀]
      exact (G.window_open.inter hJ).mem_nhds ⟨G.window_zero,hJ₀⟩))
  let c : ℝ := ‖G.linear (0,1)‖
  let η := ε / (1 + c)
  have hc : 0 ≤ c := norm_nonneg _
  have hη : 0 < η := div_pos hε (by linarith)
  let e : ℂ := v - η • G.linear (0,1)
  have he : e ∈ ball v ε := by
    rw [mem_ball,dist_eq_norm]
    change ‖v - η • G.linear (0,1) - v‖ < ε
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
    change η * c < ε
    have : η * (1+c) = ε := div_mul_cancel₀ _ (by linarith)
    linarith
  have hev : G.linear.symm e = G.linear.symm v - (0,η) := by
    change G.linear.symm (v - η • G.linear (0,1)) = _
    rw [map_sub, map_smul, G.linear.symm_apply_apply]
    congr 1
    exact Prod.ext (mul_zero _) (mul_one _)
  let a := (G.linear.symm v).1
  let b := (G.linear.symm v).2
  let d := min (d₀/2) (min (G.r/2) (δ * (if a = 0 then 1 else |a|) / 4))
  have hAbs : 0 < (if a = 0 then 1 else |a|) := by
    split
    · norm_num
    · exact abs_pos.mpr ‹a ≠ 0›
  have hd : 0 < d := lt_min (half_pos hd₀) (lt_min (half_pos G.r_pos) (div_pos (mul_pos hδ hAbs) (by norm_num)))
  have hsmall (u : ℝ) (hu : u ∈ Ioo (-d) d) : bdy u ∈ G.window ∩ J := by
    apply hdInside
    rw [mem_ball, Real.dist_eq, sub_zero]
    exact (abs_lt.mpr hu).trans ((min_le_left _ _).trans_lt (half_lt_self hd₀))
  have hT (u : ℝ) (hu : u ∈ Ioo (-d) d) (t : ℝ) (ht : t ∈ Ioo 0 δ) :
      G.height (u + t*a) < G.height u + t*(b-η) := by
    have hbu := hsmall u hu
    let z : D := ⟨bdy u,hbu.1,by change G.height u ≤ G.height u; rfl⟩
    have hHz : z ∈ A := by
      change z ∈ H ⁻¹' Subtype.val ⁻¹' U
      rw [← hJA]
      exact hbu.2
    obtain ⟨q,hq,hqRead⟩ := hstep _ hHz e he t ht
    let z' := H.symm ⟨q,hq.1⟩
    have hQ : (H z').val = q := congrArg Subtype.val (H.apply_symm_apply _)
    have hz' : z'.val = bdy u + t • G.linear.symm e := by
      apply G.linear.injective
      apply add_left_cancel (a := p x)
      calc
        p x + G.linear z'.val = p q := (G.read z').symm.trans (congrArg p hQ)
        _ = p (H z).val + t • e := hqRead
        _ = p x + G.linear (bdy u + t • G.linear.symm e) := by
          rw [G.read z, map_add, map_smul, G.linear.apply_symm_apply, ← add_assoc]
    have hside := (G.side z').1 (hQ.symm ▸ hq.2)
    rw [hz',hev] at hside
    simpa [bdy,a,b,Prod.smul_mk] using hside
  have hdr : d < G.r := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt
    (half_lt_self G.r_pos)
  refine ⟨d,η,hd,hdr,hη,?_⟩
  intro u w hu hw huw
  change η * (w-u) ≤ b*(w-u)-a*(G.height w-G.height u)
  have hgap : 0 < w-u := sub_pos.mpr huw
  have hgapSize : w-u < 2*d := by linarith [hu.1,hw.2]
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have ha₀ : a ≠ 0 := ha.ne
    have hSize : 2*d < δ*(-a) := by
      have h : d ≤ δ * (if a = 0 then 1 else |a|) / 4 :=
        (min_le_right (d₀/2) _).trans (min_le_right (G.r/2) _)
      simp only [ite_eq_right ha₀, abs_of_neg ha] at h
      change d ≤ _ at h
      linarith [mul_pos hδ (neg_pos.mpr ha)]
    let t := (w-u)/(-a)
    have ht : t ∈ Ioo 0 δ := ⟨div_pos hgap (neg_pos.mpr ha),
      (div_lt_iff₀ (neg_pos.mpr ha)).2 (hgapSize.trans hSize)⟩
    have hta : t*a = u-w := by
      dsimp [t]
      field_simp
      ring
    have hwta : w+t*a = u := by rw [hta]; ring
    have h := hT w hw t ht
    rw [hwta] at h
    have hh := mul_lt_mul_of_pos_left h (neg_pos.mpr ha)
    rw [mul_add, show -a * (t*(b-η)) = -(t*a)*(b-η) by ring, hta] at hh
    nlinarith only [hh]
  · have ht : δ/2 ∈ Ioo 0 δ := ⟨half_pos hδ,half_lt_self hδ⟩
    have h := hT u hu (δ/2) ht
    rw [ha,mul_zero,add_zero] at h
    have hbη : η < b := by
      have := pos_of_mul_pos_right (show 0 < δ/2*(b-η) by linarith) ht.1.le
      linarith
    simpa [ha] using mul_le_mul_of_nonneg_right hbη.le hgap.le
  · have ha₀ : a ≠ 0 := ha.ne'
    have hSize : 2*d < δ*a := by
      have h : d ≤ δ * (if a = 0 then 1 else |a|) / 4 :=
        (min_le_right (d₀/2) _).trans (min_le_right (G.r/2) _)
      simp only [ite_eq_right ha₀, abs_of_pos ha] at h
      change d ≤ _ at h
      linarith [mul_pos hδ ha]
    let t := (w-u)/a
    have ht : t ∈ Ioo 0 δ := ⟨div_pos hgap ha,
      (div_lt_iff₀ ha).2 (hgapSize.trans hSize)⟩
    have hta : t*a = w-u := div_mul_cancel₀ _ ha.ne'
    have huta : u+t*a = w := by rw [hta]; ring
    have h := hT u hu t ht
    rw [huta] at h
    have hh := mul_lt_mul_of_pos_left h ha
    rw [mul_add, show a * (t*(b-η)) = (t*a)*(b-η) by ring, hta] at hh
    nlinarith only [hh]

/-- The boundary-visit field has a local Lipschitz readout wherever
the actual cut-open space supplies one physical graph per visit. -/
public theorem exists_strictMaterialInward_field
    [T2Space X] [CompactSpace X] (hp : Continuous p) (hV : IsOpen V)
    (hGraph : ∀ x ∉ V, Nonempty (PhysicalBoundaryGraph p V x)) :
    ∃ v : ↥Vᶜ → ℂ, Continuous v ∧
      (∀ x, IsStrictMaterialInward p V x.val (v x)) ∧
      ∀ x, ∃ (K : ℝ≥0) (f : ℂ → ℂ), LipschitzWith K f ∧
        v =ᶠ[𝓝 x] f ∘ (p ∘ Subtype.val) := by
  let : CompactSpace ↥Vᶜ := isCompact_iff_compactSpace.mp hV.isClosed_compl.isCompact
  apply exists_inwardDirection_with_local_physical_lipschitz
    (p ∘ Subtype.val) (hp.comp continuous_subtype_val)
    (fun x ↦ {v | IsStrictMaterialInward p V x.val v})
  · exact fun _ _ _ hu hv ↦ hu.add hv
  · exact fun _ _ _ ha hv ↦ hv.smul ha
  · intro x
    obtain ⟨G⟩ := hGraph x.val x.property
    refine ⟨Subtype.val ⁻¹' G.patch,G.patch_open.preimage continuous_subtype_val,G.center_mem,?_ ,
      G.linear (0,1),?_⟩
    · intro y hy z hz hzEq
      exact Subtype.ext (G.injOn_patch hy hz hzEq)
    · exact fun _ hy ↦ G.strictMaterialInward_vertical hy

end LeanGeometry.Ilmanen1995
