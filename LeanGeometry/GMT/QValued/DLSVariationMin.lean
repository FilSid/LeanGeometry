module

public import LeanGeometry.GMT.QValued.DLSScalarLocality
import LeanGeometry.GMT.QValued.DLSLipschitzTest
import LeanGeometry.GMT.QValued.DLSJoin
import LeanGeometry.GMT.QValued.LipschitzSobolev
import Mathlib.Tactic.Linarith

/-! # Sobolev estimates with a spatially varying Lipschitz bound -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f : Source m → Sym (Source n) Q}
  {p : ℝ≥0∞} {u v : Source m → ℝ} {b c d : Fin m → Source m → ℝ}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

theorem DLSScalarBound.add (hp : 1 ≤ p) (hu : DLSScalarBound Ω p u b)
    (hv : DLSScalarBound Ω p v c) : DLSScalarBound Ω p (u + v) (b + c) := by
  refine ⟨hu.1.add hv.1,fun j => ?_⟩
  obtain ⟨g,hg,hg',he⟩ := hu.2 j
  obtain ⟨k,hk,hk',he'⟩ := hv.2 j
  exact ⟨g+k,hg.add hk,dls_partial_of_line ((hg'.line hp hu.1 hg).add
    (hk'.line hp hv.1 hk)),he.and he' |>.mono fun _ hx =>
      (abs_add_le ..).trans (add_le_add hx.1 hx.2)⟩

private theorem weaken_bound (hu : DLSScalarBound Ω p u b)
    (hb : ∀ j, b j ≤ᵐ[μΩ] c j) : DLSScalarBound Ω p u c := by
  refine ⟨hu.1,fun j => ?_⟩
  obtain ⟨g,hg,hg',he⟩ := hu.2 j
  exact ⟨_,hg,hg',he.and (hb j) |>.mono fun _ hx => hx.1.trans hx.2⟩

/-- It suffices to control a branch where that branch attains the minimum.
In particular the derivative bound on the losing branch can be arbitrary. -/
theorem DLSScalarBound.min_of_active (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p)
    (hu : DLSScalarBound Ω p u b) (hv : DLSScalarBound Ω p v c)
    (hl : ∀ j, ∀ᵐ x ∂μΩ, u x ≤ v x → b j x ≤ d j x)
    (hr : ∀ j, ∀ᵐ x ∂μΩ, v x ≤ u x → c j x ≤ d j x) :
    DLSScalarBound Ω p (fun x => Min.min (u x) (v x)) d := by
  let w (j : Fin m) (x : Source m) := max (b j x) (c j x)
  have h := (weaken_bound hu (c := w) (fun _ => Eventually.of_forall fun _ => le_max_left _ _)).min
    (weaken_bound hv (fun _ => Eventually.of_forall fun _ => le_max_right _ _)) hp hb
  choose G hg hd _ using h.2
  choose U hu' hdu hlu using hu.2
  choose V hv' hdv hlv using hv.2
  refine ⟨h.1,fun j => ⟨_,hg j,hd j,?_⟩⟩
  filter_upwards [dls_partial_eq_on hb hp h.1 hu.1 hg hu' hd hdu j,
    dls_partial_eq_on hb hp h.1 hv.1 hg hv' hd hdv j,
    hlu j,hlv j,hl j,hr j] with x h₁ h₂ h₃ h₄ h₅ h₆
  rcases le_total (u x) (v x) with hl' | hr'
  · rw [h₁ (min_eq_left hl')]
    exact h₃.trans (h₅ hl')
  rw [h₂ (min_eq_right hr')]
  exact h₄.trans (h₆ hr')

variable {R : Source m → Sym (Source n) Q → Sym (Source n) Q} {K C : ℝ≥0}

/-- Estimate a single distance probe of a moving target. A strict slack
of one in the Lipschitz coefficient forces the active reference tuple
to have size controlled by the size of the input. -/
private theorem moving_probe (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p)
    (hf : IsSobolevBound Ω p f b) (hK : ∀ x, LipschitzWith K (R x))
    (z : Sym (Source n) Q)
    {W : Sym (Source n) Q → ℝ≥0} {w : Source m → ℝ}
    (hC : ∀ P, LipschitzWith (W P) (fun x => R x P))
    (hw : MemLp w p μΩ)
    (hW : ∀ x P, dist P z ≤ (2 * (K : ℝ) + 2) * dist (f x) z → (W P:ℝ) ≤ w x)
    (T : Sym (Source n) Q) :
    DLSScalarBound Ω p (fun x => dist (R x (f x)) T)
      (fun j x => w x + ((K : ℝ) + 1) * b j x) := by
  let : IsFiniteMeasure μΩ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : ProperSpace (Sym (Source n) Q) := matching_properSpace
  let : Nonempty (Sym (Source n) Q) := ⟨z⟩
  let A := denseSeq (Sym (Source n) Q)
  let F (x : Source m) (P : Sym (Source n) Q) := dist (R x P) T
  have hF (x : Source m) : LipschitzWith K (F x) := by
    simpa only [one_mul] using! (LipschitzWith.dist_left T).comp (hK x)
  let v (P : Sym (Source n) Q) (x : Source m) := F x P + ((K : ℝ) + 1) * dist (f x) P
  let d (P : Sym (Source n) Q) (j : Fin m) (x : Source m) :=
    (W P:ℝ) + ((K : ℝ) + 1) * b j x
  have hd (P : Sym (Source n) Q) : DLSScalarBound Ω p (v P) (d P) := by
    have h₁ : DLSScalarBound Ω p (fun x => F x P) (fun _ _ => (W P:ℝ)) := by
      have hh := (memMetricSobolev_of_lipschitz Ω Ω.isOpen hb (hC P).dist_le_mul p hp).2.2 T
      exact hh
    have h₂ : DLSScalarBound Ω p (fun x => ((K : ℝ) + 1) * dist (f x) P)
        (fun j x => ((K : ℝ) + 1) * b j x) := by
      have hh : DLSScalarBound Ω p (fun x => dist (f x) P) b := hf.2 P
      simpa only [zero_add,abs_of_nonneg (by positivity : 0 ≤ (K : ℝ) + 1)] using
        hh.affine hp hb 0 ((K : ℝ)+1)
    exact h₁.add hp h₂
  have hdist (x : Source m) (P W : Sym (Source n) Q) :
      F x P - F x W ≤ K * dist P W :=
    (le_abs_self _).trans (by simpa only [Real.dist_eq] using (hF x).dist_le_mul P W)
  let a (i : ℕ) (x : Source m) := min (v (A i) x) (v z x)
  have hz (j : Fin m) : MemLp (fun x =>
      w x + ((K : ℝ) + 1) * b j x) p μΩ :=
    hw.add ((hf.1 j).1.const_mul _)
  have hle (P : Sym (Source n) Q) (x : Source m) : F x (f x) ≤ v P x := by
    unfold v
    linarith [hdist x (f x) P,dist_nonneg (x := f x) (y := P)]
  refine dls_scalarBound_of_inf hb hp hz (a := a) ?_ (hd z).1 ?_ ?_ ?_
  · intro i
    apply DLSScalarBound.min_of_active hb hp (hd (A i)) (hd z)
    · intro j
      refine Eventually.of_forall fun x hx => add_le_add_left
        (hW x _ ?_) _
      unfold v at hx
      have ht := mul_le_mul_of_nonneg_left (dist_triangle_left z (A i) (f x)) K.coe_nonneg
      linarith only [hx,ht,hdist x z (A i),dist_triangle_left (A i) z (f x)]
    intro j
    refine Eventually.of_forall fun x _ => add_le_add_left
      (hW x _ ?_) _
    rw [dist_self]
    positivity
  · intro x
    exact (neg_nonpos.mpr dist_nonneg).trans (dist_nonneg.trans (hle z x))
  · exact fun _ => min_le_right _ _
  · intro x
    refine ⟨forall_mem_range.mpr fun i => le_min (hle (A i) x) (hle z x),?_⟩
    intro y hy
    have h : y ≤ v (f x) x :=
      (denseRange_denseSeq _).induction_on (p := fun P => y ≤ v P x) (f x)
        (isClosed_le continuous_const ((hF x).continuous.add
          (continuous_const.mul (continuous_const.dist continuous_id))))
        (fun i => (hy (mem_range_self i)).trans (min_le_left _ _))
    simpa only [v,F,dist_self,mul_zero,add_zero] using h

/-- A moving target bound with a spatial coefficient chosen only on the
configurations that can attain the minimum. In particular a map fixed in
a neighborhood of z pays no spatial derivative on a smaller neighborhood. -/
theorem IsSobolevBound.moving (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p)
    (hf : IsSobolevBound Ω p f b) (hK : ∀ x, LipschitzWith K (R x))
    (z : Sym (Source n) Q) {W : Sym (Source n) Q → ℝ≥0} {w : Source m → ℝ}
    (hC : ∀ P, LipschitzWith (W P) (fun x => R x P)) (hw : MemLp w p μΩ)
    (hW : ∀ x P, dist P z ≤ (2 * (K : ℝ) + 2) * dist (f x) z → (W P:ℝ) ≤ w x) :
    IsSobolevBound Ω p (fun x => R x (f x))
      (fun j x => w x + ((K : ℝ) + 1) * b j x) := by
  refine ⟨fun j => ⟨hw.add ((hf.1 j).1.const_mul _),?_⟩,moving_probe hb hp hf hK z hC hw hW⟩
  filter_upwards [(hf.1 j).2] with x hx
  have hz : 0 ≤ w x := (W z).coe_nonneg.trans (hW x z (by rw [dist_self]; positivity))
  exact add_nonneg hz (mul_nonneg (by positivity) hx)

/-- If a target operation is uniformly Lipschitz in the tuple and its
spatial Lipschitz constant grows at most linearly in the tuple size, it
preserves the metric Sobolev class, including at the endpoints. -/
theorem MemMetricSobolev.moving_target (hb : IsBounded (Ω : Set (Source m)))
    (hf : MemMetricSobolev Ω p f) (hK : ∀ x, LipschitzWith K (R x))
    (z : Sym (Source n) Q)
    (hC : ∀ P, LipschitzWith (C * (1 + nndist P z)) (fun x => R x P)) :
    MemMetricSobolev Ω p (fun x => R x (f x)) := by
  let : IsFiniteMeasure μΩ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨b,h⟩ := hf.2.2
  have hw : MemLp (fun x => C * (1 + (2 * (K : ℝ) + 2) * dist (f x) z)) p μΩ :=
    ((memLp_const 1).add ((h.2 z).1.const_mul _)).const_mul _
  apply IsSobolevBound.memMetric (h.moving (Ω := Ω) hb hf.1 hK z hC hw _) hf.1
  intro x P hP
  simp only [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_one,coe_nndist]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hP _) C.coe_nonneg

end LeanGeometry.QValued
