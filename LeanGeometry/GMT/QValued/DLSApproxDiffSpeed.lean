module

public import LeanGeometry.GMT.QValued.DLSApproxDiff
public import LeanGeometry.GMT.QValued.DLSWhiteEnergy
import LeanGeometry.GMT.QValued.DLSIntervalSelection
import LeanGeometry.GMT.QValued.DLSWhiteEmbedding
import LeanGeometry.GMT.QValued.LipschitzSobolev
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-! # Metric speeds of sheets and intrinsic derivatives of Lipschitz maps -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter Metric Set Topology Asymptotics
open scoped ENNReal NNReal Pointwise
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {S T : Set (Source m)} {x : Source m}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Source m → Sym E Q} {a : Fin Q → E} {L : Fin Q → Source m →L[ℝ] E}

/-- At every point with a strong differential, the speed in any direction
is the product norm of the corresponding sheet velocities. -/
theorem HasQFDerivAt.metric_speed (hf : HasQFDerivAt f a L x) (v : Source m) :
    Tendsto (fun t : ℝ => dist (f (x + t • v)) (f x) / |t|) (𝓝[≠] 0)
      (𝓝 (Real.sqrt (∑ i, ‖L i v‖^2))) := by
  obtain ⟨_,b,hb,_,hd⟩ := hasQFDerivAt_iff_selection.mp hf
  simpa only [sub_zero,zero_smul,add_zero] using!
    (metric_speed_of_selection (f := fun t : ℝ => f (x + t • v))
      (g := fun t => b (x + t • v)) (v := fun i => L i v) (x := 0)
      (fun _ => congrArg Subtype.val (hb _)) (fun i => (hd i).hasLineDerivAt v))

/-- A local pointed isometry identifies all squared speeds from the
classical derivative of the embedded map, including at collisions. -/
theorem HasQFDerivAt.sq_norm_comp {N : ℕ} {ξ : Sym E Q → Source N}
    (hf : HasQFDerivAt f a L x) (hc : ContinuousAt f x)
    (hloc : ∃ δ > (0 : ℝ), ∀ t, dist (f x) t < δ → dist (ξ (f x)) (ξ t) = dist (f x) t)
    {D : Source m →L[ℝ] Source N} (hd : HasFDerivAt (ξ ∘ f) D x) (v : Source m) :
    ‖D v‖ ^ 2 = ∑ i, ‖L i v‖^2 := by
  obtain ⟨δ,hδ,he⟩ := hloc
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝[≠] 0) (𝓝 x) := by
    simpa only [Pi.add_apply,zero_smul,add_zero] using! ((continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun t : ℝ => x + t • v)).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0))
  have hnear := (hc.tendsto.comp ht).eventually (ball_mem_nhds (f x) hδ)
  have hline : HasDerivAt (fun t : ℝ => ξ (f (x + t • v))) (D v) 0 := hd.hasLineDerivAt v
  have eq : ‖D v‖ = Real.sqrt (∑ i, ‖L i v‖^2) := by
    refine tendsto_nhds_unique ((hasDerivAt_iff_tendsto_slope.mp hline).norm.congr' ?_)
      (hf.metric_speed v)
    filter_upwards [hnear] with t ht'
    have H := he (f (x + t • v)) ((dist_comm ..).trans_lt (mem_ball.mp ht'))
    rw [dist_comm,dist_comm (f x)] at H
    rw [← H,dist_eq_norm,slope_def_module,norm_smul]
    simp [div_eq_inv_mul,Real.norm_eq_abs]
  rw [eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

private theorem white_all (Q n : ℕ) :
    ∃ (N : ℕ) (ξ : Sym (Source n) Q → Source N),
      Function.Injective ξ ∧ LipschitzWith 1 ξ ∧
      ∀ a, ∃ δ > (0 : ℝ), ∀ t, dist a t < δ → dist (ξ a) (ξ t) = dist a t := by
  by_cases h : Q ≠ 0 ∧ n ≠ 0
  · let : NeZero Q := ⟨h.1⟩
    let : NeZero n := ⟨h.2⟩
    obtain ⟨N,_,_,ξ,hi,hξ,_,hloc⟩ := white_bilipschitz_embedding Q n
    exact ⟨N,ξ,hi,hξ,hloc⟩
  have he (s t : Sym (Source n) Q) : s = t := by
    apply Subtype.ext
    rw [← ofFn_sheets s,← ofFn_sheets t]
    have he' : sheets s = sheets t := by
      funext i
      have hn := not_not.mp (fun (hn : n ≠ 0) => h ⟨(Nat.zero_le _ |>.trans_lt i.isLt).ne',hn⟩)
      subst n
      exact Subsingleton.elim _ _
    rw [he']
  refine ⟨1,fun _ => 0,fun _ _ _ => he _ _,?_,fun s => ⟨1,one_pos,fun t _ => ?_⟩⟩
  · simpa using (LipschitzWith.const (α := Sym (Source n) Q) (0 : Source 1)).weaken zero_le_one
  rw [he s t,dist_self,dist_self]

variable {p : ℝ≥0∞} {Ω : Opens (Source m)} {u : Source m → Sym (Source n) Q}
    {b : Fin m → Source m → ℝ}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

/-- DLS (2.17) for Lipschitz maps, at any Sobolev exponent. -/
theorem dls_lipschitz_sheet_energy (hb : Bornology.IsBounded (Ω : Set (Source m)))
    (hp : 1 ≤ p) {K : ℝ≥0} (hu : LipschitzWith K u) (h : IsLeastSobolevBound Ω p u b) :
    ∀ᵐ x ∂μΩ, ∀ a L, HasQFDerivAt u a L x → ∀ j, b j x ^ 2 =
      ∑ i, ‖L i (EuclideanSpace.single j 1)‖ ^ 2 := by
  obtain ⟨N,ξ,hi,hξ,hloc⟩ := white_all Q n
  obtain ⟨G,hG⟩ := h.1.vectorGradient hb hp hξ
  have hL := hξ.comp hu
  have hlocal : LocallyLipschitzOn Ω (ξ ∘ u) := fun _ _ =>
    ⟨_,univ,univ_mem,hL.lipschitzOnWith⟩
  have hw := hlocal.hasWeakFDerivOn_fderiv (Ω := Ω) (μ := volume)
  have he (j : Fin m) := (dls_white_partial_eq hb hp hi hξ hloc h hG j).trans
    (((hG.2 j).2.ae_eq (hw.hasWeakLineDerivOn _)).fun_comp norm)
  filter_upwards [ae_all_iff.mpr he,ae_restrict_of_ae hL.ae_differentiableAt]
    with x hx hd a L hg j
  rw [hx j]
  exact hg.sq_norm_comp hu.continuous.continuousAt (hloc _) hd.hasFDerivAt _

end LeanGeometry.QValued
