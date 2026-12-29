module

public import LeanGeometry.Analysis.PDE.SmoothPasting
public import LeanGeometry.Analysis.PDE.TimeJetExtension
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Extension at initial time by prescribing pure time derivatives

Differentiating tangentially to the initial face recovers all mixed
derivatives from the pure time derivatives. This permits smooth gluing
once a Borel extension realizes the prescribed time derivatives.
For the initial endpoint in Tosatti, KAWA §3.3, one first needs full
one-sided smoothness in space and time. This lemma then supplies a
two-sided germ in each chart, without prescribing the solution at
negative times.
-/

public section

namespace LeanGeometry
open Set Filter
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Set E} {T : ℝ} {u v : E × ℝ → F} {s : Set (E × ℝ)}

private noncomputable def dir (s : Set (E × ℝ)) (a : E × ℝ)
    (u : E × ℝ → F) (y : E × ℝ) : F := fderivWithin ℝ u s y a

private theorem smooth_dir (hs : UniqueDiffOn ℝ s) (hu : ContDiffOn ℝ ∞ u s) (a : E × ℝ) :
    ContDiffOn ℝ ∞ (dir s a u) s :=
  (hu.fderivWithin hs (by simp)).clm_apply contDiffOn_const

private theorem smooth_dir_iterate (hs : UniqueDiffOn ℝ s) (hu : ContDiffOn ℝ ∞ u s)
    (a : E × ℝ) (n : ℕ) : ContDiffOn ℝ ∞ ((dir s a)^[n] u) s := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact smooth_dir hs ih a

private theorem commute_dir (hs : UniqueDiffOn ℝ s) (hi : s ⊆ closure (interior s))
    (hu : ContDiffOn ℝ ∞ u s) (a b : E × ℝ) (p : E × ℝ) (hp : p ∈ s) :
    dir s a (dir s b u) p = dir s b (dir s a u) p := by
  have h := (hu p hp).isSymmSndFDerivWithinAt (by simp) hs (hi hp) hp
  have hd := (hu.fderivWithin hs (m := ∞) (by simp)).differentiableOn (by simp) p hp
  unfold dir
  rw [fderivWithin_clm_apply (hs p hp) hd (differentiableWithinAt_const b),
    fderivWithin_clm_apply (hs p hp) hd (differentiableWithinAt_const a)]
  simp [h a b]

private theorem commute_dir_iterate (hs : UniqueDiffOn ℝ s) (hi : s ⊆ closure (interior s))
    (hu : ContDiffOn ℝ ∞ u s) (a b : E × ℝ) (n : ℕ) :
    EqOn ((dir s a)^[n] (dir s b u)) (dir s b ((dir s a)^[n] u)) s := by
  induction n with
  | zero => exact fun _ _ ↦ rfl
  | succ n ih =>
    intro p hp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (dir s a) n u]
    exact (congrArg (fun d : (E × ℝ) →L[ℝ] F ↦ d a) (fderivWithin_congr' ih hp)).trans
      (commute_dir hs hi (smooth_dir_iterate hs hu a n) a b p hp)

private theorem first_jet (ho : IsOpen Ω) (hT : 0 < T)
    (hu : ContDiffOn ℝ ∞ u (Ω ×ˢ Icc 0 T)) (hv : ContDiffOn ℝ ∞ v (Ω ×ˢ Icc 0 T))
    (he : ∀ x ∈ Ω, u (x, 0) = v (x, 0)) (x : E) (hx : x ∈ Ω)
    (ht : dir (Ω ×ˢ Icc 0 T) (0, 1) u (x, 0) = dir (Ω ×ˢ Icc 0 T) (0, 1) v (x, 0))
    (a : E × ℝ) :
    dir (Ω ×ˢ Icc 0 T) a u (x, 0) = dir (Ω ×ˢ Icc 0 T) a v (x, 0) := by
  have hd {f : E × ℝ → F} (h : ContDiffOn ℝ ∞ f (Ω ×ˢ Icc 0 T)) :
      HasFDerivAt (fun y ↦ f (y, 0))
        ((fderivWithin ℝ f (Ω ×ˢ Icc 0 T) (x, 0)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x := by
    apply (h.differentiableOn (by simp) (x, 0) ⟨hx, le_rfl, hT.le⟩).hasFDerivWithinAt.comp_hasFDerivAt
      x (hasFDerivAt_prodMk_left x (0 : ℝ))
    filter_upwards [ho.mem_nhds hx] with y hy
    exact ⟨hy, le_rfl, hT.le⟩
  have hd' := (hd hu).unique ((hd hv).congr_of_eventuallyEq
    (show (fun y ↦ u (y, 0)) =ᶠ[𝓝 x] fun y ↦ v (y, 0) from
      eventually_of_mem (ho.mem_nhds hx) he))
  have h0 : dir (Ω ×ˢ Icc 0 T) (a.1, 0) u (x, 0) = dir (Ω ×ˢ Icc 0 T) (a.1, 0) v (x, 0) :=
    DFunLike.congr_fun hd' a.1
  unfold dir at *
  rw [show a = (a.1, 0) + a.2 • ((0, 1) : E × ℝ) by ext <;> simp,
    map_add, map_add, map_smul, map_smul, ht, h0]

/-- Induct on total order. A directional derivative inherits equality of
all time derivatives by commutation and differentiation of the face trace. -/
private theorem all_jets (ho : IsOpen Ω) (hT : 0 < T)
    (hu : ContDiffOn ℝ ∞ u (Ω ×ˢ Icc 0 T)) (hv : ContDiffOn ℝ ∞ v (Ω ×ˢ Icc 0 T))
    (he : ∀ n : ℕ, ∀ x ∈ Ω, (dir (Ω ×ˢ Icc 0 T) (0, 1))^[n] u (x, 0) =
      (dir (Ω ×ˢ Icc 0 T) (0, 1))^[n] v (x, 0)) (k : ℕ) (x : E) (hx : x ∈ Ω) :
    iteratedFDerivWithin ℝ k u (Ω ×ˢ Icc 0 T) (x, 0) =
      iteratedFDerivWithin ℝ k v (Ω ×ˢ Icc 0 T) (x, 0) := by
  let s := Ω ×ˢ Icc 0 T
  have hs : UniqueDiffOn ℝ s := ho.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  have hi : s ⊆ closure (interior s) := by
    rw [show s = Ω ×ˢ Icc 0 T from rfl, interior_prod_eq, ho.interior_eq,
      interior_Icc, closure_prod_eq, closure_Ioo hT.ne]
    exact prod_mono_left subset_closure
  have hmem (y : E) (hy : y ∈ Ω) : (y, (0 : ℝ)) ∈ s := ⟨hy, le_rfl, hT.le⟩
  induction k generalizing u v with
  | zero =>
    ext m
    rw [iteratedFDerivWithin_zero_apply, iteratedFDerivWithin_zero_apply]
    exact he 0 x hx
  | succ k ih =>
    have hd (a : E × ℝ) (n : ℕ) (y : E) (hy : y ∈ Ω) :
        (dir s (0, 1))^[n] (dir s a u) (y, 0) = (dir s (0, 1))^[n] (dir s a v) (y, 0) := by
      refine (commute_dir_iterate hs hi hu (0, 1) a n (hmem y hy)).trans
        (Eq.trans ?_ (commute_dir_iterate hs hi hv (0, 1) a n (hmem y hy)).symm)
      exact first_jet ho hT (smooth_dir_iterate hs hu _ n) (smooth_dir_iterate hs hv _ n)
        (he n) y hy (by simpa only [Function.iterate_succ_apply'] using he (n + 1) y hy) a
    ext m
    have hmk : (k : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    rw [iteratedFDerivWithin_succ_apply_right hs (hmem x hx),
      iteratedFDerivWithin_succ_apply_right hs (hmem x hx),
      ← iteratedFDerivWithin_clm_apply_const_apply hs
        (hu.fderivWithin hs (m := ∞) (by simp)) hmk (hmem x hx),
      ← iteratedFDerivWithin_clm_apply_const_apply hs
        (hv.fderivWithin hs (m := ∞) (by simp)) hmk (hmem x hx)]
    exact DFunLike.congr_fun (ih (smooth_dir hs hu _) (smooth_dir hs hv _) (hd _)) _

private theorem dir_iterate_mono {r : Set (E × ℝ)} (hs : UniqueDiffOn ℝ s)
    (hr : UniqueDiffOn ℝ r) (hrs : r ⊆ s) (hu : ContDiffOn ℝ ∞ u s) (a : E × ℝ)
    (n : ℕ) : EqOn ((dir r a)^[n] u) ((dir s a)^[n] u) r := by
  induction n with
  | zero => exact fun _ _ ↦ rfl
  | succ n ih =>
    intro y hy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact DFunLike.congr_fun ((fderivWithin_congr' (𝕜 := ℝ) ih hy).trans
      (fderivWithin_subset hrs (hr y hy)
        ((smooth_dir_iterate hs hu a n).differentiableOn (by simp) y (hrs hy)))) a

private theorem dir_time_univ (hv : ContDiff ℝ ∞ v) (k : ℕ) (x : E) (t : ℝ) :
    (dir univ (0, 1))^[k] v (x, t) = iteratedDeriv k (fun r ↦ v (x, r)) t := by
  induction k generalizing v with
  | zero =>
    rw [iteratedDeriv_zero]
    rfl
  | succ k ih =>
    have h : ContDiff ℝ ∞ (dir univ (0, 1) v) :=
      contDiffOn_univ.mp (smooth_dir uniqueDiffOn_univ hv.contDiffOn _)
    rw [Function.iterate_succ_apply, ih h, iteratedDeriv_succ']
    have h' : (fun r ↦ dir univ (0, 1) v (x, r)) = deriv (fun r ↦ v (x, r)) := by
      funext r
      have d := (hv.differentiable (by simp) (x, r)).hasFDerivAt.comp_hasDerivAt r
        ((hasFDerivAt_prodMk_right (𝕜 := ℝ) x r).hasDerivAt)
      unfold dir
      rw [fderivWithin_univ]
      exact d.deriv.symm
    rw [h']

variable [FiniteDimensional ℝ E]

/-- A function smooth on a closed time interval has a smooth extension in
both variables across the initial face near any compact spatial subset. The
same extension works on the entire smaller cylinder at all times below `T`. -/
theorem exists_extension_near_initial_face {u : E × ℝ → ℝ} {K : Set E}
    (ho : IsOpen Ω) (hT : 0 < T)
    (hu : ContDiffOn ℝ ∞ u (Ω ×ˢ Icc 0 T)) (hk : IsCompact K) (hko : K ⊆ Ω) :
    ∃ W : Set E, IsOpen W ∧ K ⊆ W ∧ W ⊆ Ω ∧ ∃ g : E × ℝ → ℝ,
      ContDiffOn ℝ ∞ g (W ×ˢ Iio T) ∧ EqOn g u (W ×ˢ Icc 0 T) := by
  let s := Ω ×ˢ Icc 0 T
  have hs : UniqueDiffOn ℝ s := ho.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  let a (n : ℕ) (x : E) := (dir s (0, 1))^[n] u (x, 0)
  have ha (n : ℕ) : ContDiffOn ℝ ∞ (a n) Ω :=
    (smooth_dir_iterate hs hu (0, 1) n).comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun _ hx ↦ ⟨hx, le_rfl, hT.le⟩)
  let := FiniteDimensional.proper_real E
  obtain ⟨L, hl, hkL, hlo⟩ := exists_compact_between hk ho hko
  obtain ⟨v, hv, he⟩ := exists_time_jet_extension ho hl hlo a ha
  let W := interior L
  let r := W ×ˢ Icc 0 T
  have hw : W ⊆ Ω := interior_subset.trans hlo
  have hr : UniqueDiffOn ℝ r := isOpen_interior.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  have hrs : r ⊆ s := prod_mono_left hw
  have hmem (x : E) (hx : x ∈ W) : (x, (0 : ℝ)) ∈ r := ⟨hx, le_rfl, hT.le⟩
  have hm (n : ℕ) (x : E) (hx : x ∈ W) :
      (dir r (0, 1))^[n] u (x, 0) = (dir r (0, 1))^[n] v (x, 0) := by
    rw [dir_iterate_mono hs hr hrs hu (0, 1) n (hmem x hx),
      dir_iterate_mono uniqueDiffOn_univ hr (subset_univ r) hv.contDiffOn (0, 1) n (hmem x hx),
      dir_time_univ hv, he n x (interior_subset hx)]
  refine ⟨W, isOpen_interior, hkL, hw, fun p ↦ if p.2 < 0 then v p else u p,
    contDiffOn_paste_time isOpen_interior hT (hu.mono hrs) hv ?_,
    fun p hp ↦ ite_eq_right (not_lt.mpr hp.2.1)⟩
  intro k x hx
  exact (all_jets isOpen_interior hT (hu.mono hrs) hv.contDiffOn hm k x hx).trans
    (iteratedFDerivWithin_eq_iteratedFDeriv hr
      (hv.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) (hmem x hx))

/-- At every point of the initial face one obtains a smooth ambient germ
which agrees with the given function within its domain. -/
theorem exists_extension_at_initial_time {u : E × ℝ → ℝ} {x : E}
    (ho : IsOpen Ω) (hT : 0 < T)
    (hu : ContDiffOn ℝ ∞ u (Ω ×ˢ Icc 0 T)) (hx : x ∈ Ω) :
    ∃ g : E × ℝ → ℝ, ContDiffAt ℝ ∞ g (x, 0) ∧
      u =ᶠ[𝓝[Ω ×ˢ Icc 0 T] (x, 0)] g := by
  obtain ⟨W, hw, hxw, _, g, hg, he⟩ := exists_extension_near_initial_face ho hT hu
    isCompact_singleton (singleton_subset_iff.mpr hx)
  have hn := (hw.prod isOpen_Iio).mem_nhds (show (x, (0 : ℝ)) ∈ W ×ˢ Iio T from
    ⟨hxw (mem_singleton _), hT⟩)
  refine ⟨g, hg.contDiffAt hn, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with p hp hp'
  exact (he ⟨hp'.1, hp.2⟩).symm

end LeanGeometry
