module

public import LeanGeometry.GMT.QValued.DLSApproxOpen
import LeanGeometry.GMT.QValued.DLSTraceBall
import LeanGeometry.GMT.QValued.DLSScalarCalculus
import LeanGeometry.GMT.QValued.HirschRetraction

/-! # Two components and the constants in DLS Propositions 2.5 and 4.4

On two short separated intervals take a one-sheet map equal to zero
and one respectively. Its derivative is identically zero. Every map of
Lipschitz constant at most two differs on a whole component. Thus the
gradient-only estimate (4.6) needs connectedness, and the multiplier
in (2.9) cannot be uniform in p when Lip ≤ λ is prescribed.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Metric Set Topology Module TopologicalSpace
open TauCeti
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

local notation "X" => Source 1

private theorem lipschitz_union {A B : Opens X}
    (hA : IsDLSLipschitzDomain (n := 0) A) (hB : IsDLSLipschitzDomain (n := 0) B)
    (hd : Disjoint (closure (A : Set X)) (closure (B : Set X))) :
    IsDLSLipschitzDomain (n := 0) (A ⊔ B) := by
  intro y hy
  rcases frontier_union_subset (A : Set X) B hy with h|h
  · obtain ⟨s,a,e,φ,K,hs,hys,hφ,he⟩ := hA y h.1
    refine ⟨s ∩ (closure (B : Set X))ᶜ,a,e,φ,K,hs.inter isClosed_closure.isOpen_compl,
      ⟨hys,Set.disjoint_left.mp hd (frontier_subset_closure h.1)⟩,
      hφ.mono (image_mono inter_subset_left),fun x hx => ?_⟩
    exact (or_iff_left (fun hxB => hx.2 (subset_closure hxB))).trans (he x hx.1)
  obtain ⟨s,a,e,φ,K,hs,hys,hφ,he⟩ := hB y h.2
  refine ⟨s ∩ (closure (A : Set X))ᶜ,a,e,φ,K,hs.inter isClosed_closure.isOpen_compl,
    ⟨hys,Set.disjoint_left.mp hd.symm (frontier_subset_closure h.2)⟩,
    hφ.mono (image_mono inter_subset_left),fun x hx => ?_⟩
  exact (or_iff_right (fun hxA => hx.2 (subset_closure hxA))).trans (he x hx.1)

private theorem locally_constant_sobolev {Ω : Opens X}
    (hb : Bornology.IsBounded (Ω : Set X)) {f : X → Sym X 1}
    (hl : ∀ x ∈ Ω, ∀ᶠ y in 𝓝 x, f y = f x)
    (hf : ∀ x, dlsValueSize f x ≤ 1) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    MemMetricSobolev Ω p f ∧ IsLeastSobolevBound Ω p f (fun _ _ => 0) := by
  let : MeasurableSpace (Sym X 1) := borel _
  let : BorelSpace (Sym X 1) := ⟨rfl⟩
  let : ProperSpace (Sym X 1) := matching_properSpace
  let : IsFiniteMeasure (volume.restrict (Ω : Set X)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hc : ContinuousOn f (Ω : Set X) := fun x hx =>
    (continuousAt_const.congr (show f =ᶠ[𝓝 x] fun _ => f x from hl x hx).symm).continuousWithinAt
  have hm := hc.aemeasurable (μ := volume) Ω.isOpen.measurableSet
  suffices h : IsSobolevBound Ω p f (fun _ _ => 0) from
    ⟨⟨hp,hm,_,h⟩,h,fun _ h' j => (h'.1 j).2⟩
  refine ⟨fun _ => ⟨memLp_const _,Eventually.of_forall fun _ => le_rfl⟩, fun T => ?_⟩
  let u (x : X) := matchingDist (f x) T
  have hu : MemLp u p (volume.restrict (Ω : Set X)) := by
    have hmeas : AEMeasurable u (volume.restrict (Ω : Set X)) :=
      (show Continuous (fun a : Sym X 1 => dist a T) from
        continuous_id.dist continuous_const).measurable.comp_aemeasurable hm
    refine MemLp.of_bound hmeas.aestronglyMeasurable (1 + dist (Sym.replicate 1 0) T) ?_
    filter_upwards with x
    change ‖dist (f x) T‖ ≤ _
    rw [Real.norm_of_nonneg dist_nonneg]
    exact (dist_triangle _ (Sym.replicate 1 0) _).trans (add_le_add_left (hf x) _)
  refine ⟨hu,fun j => ⟨fun _ => 0,memLp_const _,dls_partial_of_line (Ω := Ω) ?_,
    Eventually.of_forall fun _ => by simp⟩⟩
  apply hasWeakLineDerivOn_of_hasLineDerivAt
    (locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable hp))
    locallyIntegrableOn_zero
  intro x hx
  have he : u =ᶠ[𝓝 x] fun _ => u x := (hl x hx).mono fun _ he =>
    congrArg (fun a => matchingDist a T) he
  exact ((hasFDerivAt_const (𝕜 := ℝ) (u x) x).congr_of_eventuallyEq he).hasLineDerivAt _

private theorem two_components :
    ∃ (Ω : Opens X) (f : X → Sym X 1) (V : ℝ≥0∞),
      Bornology.IsBounded (Ω : Set X) ∧ IsDLSLipschitzDomain (n := 0) Ω ∧
      0 < V ∧ V ≠ ∞ ∧ volume (Ω : Set X) ≤ 2*V ∧ (∀ x, dlsValueSize f x ≤ 1) ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → MemMetricSobolev Ω p f ∧
        IsLeastSobolevBound Ω p f (fun _ _ => 0)) ∧
      ∀ g : X → Sym X 1, LipschitzOnWith 2 g (Ω : Set X) →
        V ≤ volume.restrict (Ω : Set X) (dlsMismatch f g) := by
  let e : X := EuclideanSpace.single 0 1
  let c : X := EuclideanSpace.single 0 (1/4)
  let r := (1:ℝ)/16
  have hr : 0 < r := by unfold r; norm_num
  have hc : dist (0:X) c = 1/4 := by simp [c]
  let A : Opens X := ⟨ball 0 r,isOpen_ball⟩
  let B : Opens X := ⟨ball c r,isOpen_ball⟩
  let Ω := A ⊔ B
  have hd : Disjoint (closure (A : Set X)) (closure (B : Set X)) := by
    change Disjoint (closure (ball 0 r)) (closure (ball c r))
    rw [closure_ball _ hr.ne',closure_ball _ hr.ne']
    exact Set.disjoint_left.mpr fun x hx hy => by
      have := dist_triangle_left 0 c x
      unfold r at *
      linarith [mem_closedBall.mp hx,mem_closedBall.mp hy]
  have hb : Bornology.IsBounded (Ω : Set X) := isBounded_ball.union isBounded_ball
  let a := Sym.replicate 1 (0 : X)
  let b := Sym.replicate 1 e
  have hdab : dist b a = 1 := by
    change matchingDist _ _ = _
    rw [matchingDist_one_replicate]
    simp [e]
  classical
  let f : X → Sym X 1 := fun x => if x ∈ A then a else b
  have hA (x : X) (hx : x ∈ A) : f x = a := ite_eq_left hx
  have hB (x : X) (hx : x ∈ B) : f x = b :=
    ite_eq_right (fun h => Set.disjoint_left.mp hd (subset_closure h) (subset_closure hx))
  have hc' : ∀ x ∈ Ω, ∀ᶠ y in 𝓝 x, f y = f x := by
    intro x hx
    rcases (show x ∈ A ∨ x ∈ B from hx) with hx|hx
    · filter_upwards [A.isOpen.mem_nhds hx] with y hy using (hA _ hy).trans (hA _ hx).symm
    filter_upwards [B.isOpen.mem_nhds hx] with y hy using (hB _ hy).trans (hB _ hx).symm
  have hf (x : X) : dlsValueSize f x ≤ 1 := by
    change dist (f x) a ≤ 1
    unfold f
    split <;> simp [hdab]
  let V := volume (A : Set X)
  have he : volume (B : Set X) = V := Measure.addHaar_ball_center volume c r
  refine ⟨Ω,f,V,hb,lipschitz_union (IsDLSLipschitzDomain.ball _ _)
    (IsDLSLipschitzDomain.ball _ _) hd,measure_ball_pos volume 0 hr,measure_ball_lt_top.ne,
    (measure_union_le (A : Set X) B).trans_eq (by rw [he,two_mul]),
    hf,locally_constant_sobolev hb hc' hf,fun g hg => ?_⟩
  rw [Measure.restrict_apply' Ω.isOpen.measurableSet]
  by_cases h : ∃ x ∈ A, f x = g x
  · obtain ⟨x,hx,hgx⟩ := h
    rw [← he]
    apply measure_mono
    intro y hy
    refine ⟨?_,Or.inr hy⟩
    intro hgy
    have ht := hg.dist_le_mul x (Or.inl hx) y (Or.inr hy)
    rw [← hgx,← hgy,hA x hx,hB y hy,dist_comm a b,hdab,NNReal.coe_ofNat] at ht
    have hx' : dist x 0 < 1/16 := mem_ball.mp hx
    have hy' : dist c y < 1/16 := by rw [dist_comm]; exact mem_ball.mp hy
    linarith [dist_triangle x 0 y,dist_triangle 0 c y]
  exact measure_mono fun x hx => ⟨fun hgx => h ⟨x,hx,hgx⟩,Or.inl hx⟩


/-- Failure of the unqualified gradient-only estimate (4.6). The least
partial bound vanishes, so (4.6) would force every exceptional measure
to vanish. Even at p = 1 every proposed Lipschitz multiplier fails. -/
theorem dls_proposition_4_4_counterexample :
    ∃ (Ω : Opens X) (f : X → Sym X 1), Bornology.IsBounded (Ω : Set X) ∧
      IsDLSLipschitzDomain (n := 0) Ω ∧ MemMetricSobolev Ω 1 f ∧
      IsLeastSobolevBound Ω 1 f (fun _ _ => 0) ∧
      ∀ C : ℝ≥0, ∃ t : ℝ≥0, 0 < t ∧
        ∀ g : X → Sym X 1, LipschitzOnWith (C*t) g (Ω : Set X) →
          0 < volume.restrict (Ω : Set X) (dlsMismatch f g) := by
  obtain ⟨Ω,f,V,hb,h,hv,_,_,_,hf,he⟩ := two_components
  refine ⟨Ω,f,hb,h,(hf 1 le_rfl).1,(hf 1 le_rfl).2,fun C => ?_⟩
  refine ⟨(C+1)⁻¹,by positivity,fun g hg => hv.trans_le (he g (hg.weaken ?_))⟩
  rw [← div_eq_mul_inv]
  exact (div_le_one (by positivity : 0 < C+1)).mpr le_self_add |>.trans one_le_two

/-- Failure of an absolute coefficient in (2.9) independent of p.
The same open set, map, and level λ = 2 work against every coefficient.
The least derivative size is zero, so only the value term remains. -/
theorem dls_proposition_2_5_counterexample :
    ∃ (Ω : Opens X) (f : X → Sym X 1), Bornology.IsBounded (Ω : Set X) ∧
      IsDLSLipschitzDomain (n := 0) Ω ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → MemMetricSobolev Ω p f ∧
        IsLeastSobolevBound Ω p f (fun _ _ => 0)) ∧
      ∀ A : ℝ≥0, ∃ p : ℕ, 1 ≤ p ∧
        ∀ g : X → Sym X 1, LipschitzOnWith 2 g (Ω : Set X) →
          (A : ℝ≥0∞) * (∫⁻ x in (Ω : Set X), ‖dlsValueSize f x‖ₑ ^ p) <
            2^p * volume.restrict (Ω : Set X) (dlsMismatch f g) := by
  obtain ⟨Ω,f,V,hb,h,hv,hfin,hvol,hval,hf,he⟩ := two_components
  refine ⟨Ω,f,hb,h,hf,fun A => ?_⟩
  obtain ⟨p,hp⟩ := ENNReal.exists_nat_gt (show (A : ℝ≥0∞)*2 ≠ ∞ by finiteness)
  have hp0 : 1 ≤ p := by
    exact Nat.one_le_iff_ne_zero.mpr fun he => by simp [he] at hp
  have hpow := hp.trans (show (p : ℝ≥0∞) < 2^p by exact_mod_cast Nat.lt_two_pow_self)
  refine ⟨p,hp0,fun g hg => ?_⟩
  have hI : (∫⁻ x in (Ω : Set X), ‖dlsValueSize f x‖ₑ ^ p) ≤ 2*V := by
    refine le_trans (lintegral_mono (g := fun _ => (1:ℝ≥0∞)) fun x => ?_) ?_
    · have h1 : ‖dlsValueSize f x‖ₑ ≤ 1 := by
        rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg
          (show 0 ≤ dlsValueSize f x from dist_nonneg (x := f x) (y := Sym.replicate 1 0))]
        simpa using ENNReal.ofReal_le_ofReal (hval x)
      exact pow_le_one₀ zero_le h1
    simpa using hvol
  exact (mul_le_mul_right hI _).trans_lt (by
    rw [← mul_assoc]
    exact (ENNReal.mul_lt_mul_left hv.ne' hfin hpow).trans_le (mul_le_mul_right (he g hg) _))

end LeanGeometry.QValued
