module

public import LeanGeometry.GMT.QValued.Sobolev
public import LeanGeometry.GMT.QValued.MatchingTopology
public import TauCeti.Analysis.Sobolev.W1p.Basic
import LeanGeometry.GMT.QValued.DLSBoundaryReconstruction
import LeanGeometry.GMT.QValued.DLSProbeSobolev
import LeanGeometry.GMT.QValued.DistanceProbes
import LeanGeometry.GMT.QValued.DLSMorreyScalar
import TauCeti.Analysis.Sobolev.W1p.DirichletGrowth

/-! # Interior Hölder estimates from local growth of the Dirichlet integral

De Lellis–Spadaro, *Q-valued functions revisited*, Propositions 2.14 and 4.8.
Use balls about every center as in (2.14) and allow the constant to depend
on the exponent. The same representative works on all interior balls.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter TopologicalSpace Set Metric TauCeti
open scoped Topology ENNReal
attribute [local instance] matchingMetric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {m Q : ℕ}

/-- Essential limit at each point. Used only where convergence has been proved. -/
def dlsEssentialRep (f : Source m → Sym E Q) (x : Source m) : Sym E Q :=
  letI : Nonempty (Sym E Q) := ⟨f x⟩
  limUnder (𝓝 x ⊓ ae volume) f

/-- A common Hölder bound for continuous versions of the distance probes
gives the same bound for the essential representative, without a loss in Q. -/
theorem dls_holder_of_dense_probes {s : Set (Source m)} (hs : IsOpen s)
    {α L : ℝ} (hα : 0 < α) (T : ℕ → Sym E Q) (hT : DenseRange T)
    (f : Source m → Sym E Q) (g : ℕ → Source m → ℝ)
    (he : ∀ i, (fun x => matchingDist (f x) (T i)) =ᵐ[volume.restrict s] g i)
    (hg : ∀ i, ∀ x ∈ s, ∀ y ∈ s, dist (g i x) (g i y) ≤ L * dist x y ^ α) :
    f =ᵐ[volume.restrict s] dlsEssentialRep f ∧
      ∀ x ∈ s, ∀ y ∈ s, matchingDist (dlsEssentialRep f x) (dlsEssentialRep f y) ≤
        L * dist x y ^ α := by
  let : ProperSpace (Sym E Q) := matching_properSpace
  have hF (x : Source m) (hx : x ∈ s) (i : ℕ) :
      matchingDist (dlsEssentialRep f x) (T i) = g i x := by
    let l := 𝓝 x ⊓ ae (volume : Measure (Source m))
    have : l.NeBot := by
      refine inf_neBot_iff.mpr fun U hU A hA => ?_
      rw [inter_comm]
      exact (Measure.dense_of_ae (μ := volume) (p := fun y => y ∈ A) hA).inter_nhds_nonempty hU
    have ht (j : ℕ) : Tendsto (fun z => dist (f z) (T j)) l (𝓝 (g j x)) := by
      have h0 : Tendsto (fun z => L * dist z x ^ α) l (𝓝 0) := by
        have hid : Tendsto (fun z => z) l (𝓝 x) := tendsto_id.mono_left inf_le_left
        simpa [Real.zero_rpow hα.ne'] using
          ((hid.dist (tendsto_const_nhds (x := x))).rpow_const (.inr hα.le)).const_mul L
      refine tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0)
      have hnear : ∀ᶠ z in l, z ∈ s :=
        (eventually_mem_set.mpr (hs.mem_nhds hx)).filter_mono inf_le_left
      have he' : ∀ᶠ z in l, z ∈ s → dist (f z) (T j) = g j z :=
        (ae_imp_of_ae_restrict (he j)).filter_mono inf_le_right
      filter_upwards [hnear, he'] with z hz ez
      rw [ez hz]
      exact hg j z hz x hx
    obtain ⟨z,hz⟩ := dls_filter_limit_of_dense_probes T hT f (fun j => g j x) ht
    have hz' : dlsEssentialRep f x = z := hz.limUnder_eq
    rw [hz']
    exact tendsto_nhds_unique (hz.dist tendsto_const_nhds) (ht i)
  constructor
  · filter_upwards [ae_restrict_mem hs.measurableSet, ae_all_iff.mpr he] with x hx ex
    apply dist_le_zero.mp
    apply (matchingDist_le_iff_probes T hT _ _ _).mpr
    intro i
    simp [hF x hx i, show matchingDist (f x) (T i) = g i x from ex i]
  · intro x hx y hy
    apply (matchingDist_le_iff_probes T hT _ _ _).mpr
    intro i
    rw [hF x hx i, hF y hy i]
    exact hg i x hx y hy

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Each distance probe has a scalar Sobolev representative whose energy
on every subdomain is bounded by the integral of the common bounds there. -/
theorem IsSobolevBound.probe_energy {Ω : Opens (Source m)}
    {f : Source m → Sym E Q} {b : Fin m → Source m → ℝ}
    (hb : IsSobolevBound Ω 2 f b) (T : Sym E Q) :
    ∃ w : W1p volume Ω 2,
      (W1p.valueL w : Source m → ℝ) =ᵐ[volume.restrict (Ω : Set (Source m))]
        (fun x => matchingDist (f x) T) ∧
      ∀ s ⊆ (Ω : Set (Source m)), (∫ x in s, ‖W1p.gradient w x‖ ^ 2) ≤
        ∫ x in s, ∑ j, (b j x)^2 := by
  choose g hg hd hle using (hb.2 T).2
  obtain ⟨w,hw,hw'⟩ := dls_w1p_of_weak_partials (Ω := Ω) (hb.2 T).1 hg hd
  refine ⟨w,hw,fun s hs => ?_⟩
  have hi : IntegrableOn (fun x => ‖W1p.gradient w x‖ ^ 2) (Ω : Set (Source m)) :=
    (MeasureTheory.Lp.memLp (TauCeti.W1p.gradient w)).norm.integrable_sq
  have hi' : IntegrableOn (fun x => ∑ j, (b j x)^2) (Ω : Set (Source m)) :=
    integrable_finsetSum Finset.univ fun j _ => (hb.1 j).1.integrable_sq
  refine integral_mono_ae (hi.mono_set hs) (hi'.mono_set hs) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs (ae_all_iff.mpr hw'),
    ae_restrict_of_ae_restrict_of_subset hs (ae_all_iff.mpr hle)] with x hx hy
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs]
  exact Finset.sum_le_sum fun j _ =>
    pow_le_pow_left₀ (abs_nonneg _) ((congrArg abs (hx j)).le.trans (hy j)) 2

universe u

/-- DLS 2.14, with the exponent included among the parameters of the
constant. A bound for all centers and almost every admissible radius
suffices. The constant is independent of the target and multiplicity. -/
theorem dls_proposition_2_14_corrected (m : ℕ) {α δ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {Q : ℕ} (f : Source m → Sym E Q)
      (b : Fin m → Source m → ℝ) (A : ℝ),
      IsSobolevBound (ball (0 : Source m) 1) 2 f b →
      (∀ y ∈ ball (0 : Source m) 1, ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) (1 - ‖y‖)),
        (∫ x in ball y r, ∑ j, (b j x)^2) ≤ A * r ^ ((m : ℝ) - 2 + 2 * α)) →
      f =ᵐ[volume.restrict (ball 0 δ)] dlsEssentialRep f ∧
      ∀ x ∈ ball (0 : Source m) δ, ∀ y ∈ ball (0 : Source m) δ,
        matchingDist (dlsEssentialRep f x) (dlsEssentialRep f y) ≤
          C * Real.sqrt A * dist x y ^ α := by
  obtain ⟨C,hC,h⟩ := dls_morrey_scalar m hα hδ hδ1
  refine ⟨C,hC,?_⟩
  intro E _ _ _ Q f b A hb hgrowth
  have hA : 0 ≤ A := by
    have h0 := hgrowth 0 (mem_ball_self one_pos)
    rw [norm_zero,sub_zero] at h0
    have : NeZero (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ⟨by simp [Measure.restrict_eq_zero]⟩
    obtain ⟨r,hr,he⟩ := ((ae_restrict_mem measurableSet_Ioo).and h0).exists
    exact nonneg_of_mul_nonneg_left ((integral_nonneg fun x =>
      Finset.sum_nonneg fun j _ => sq_nonneg (b j x)).trans he) (Real.rpow_pos_of_pos hr.1 _)
  let : ProperSpace (Sym E Q) := matching_properSpace
  let : Nonempty (Sym E Q) := ⟨f 0⟩
  let T := denseSeq (Sym E Q)
  have hp (i : ℕ) : ∃ g : Source m → ℝ,
      (fun x => matchingDist (f x) (T i)) =ᵐ[volume.restrict (ball 0 δ)] g ∧
      ∀ x ∈ ball (0 : Source m) δ, ∀ y ∈ ball (0 : Source m) δ,
        dist (g x) (g y) ≤ C * Real.sqrt A * dist x y ^ α := by
    obtain ⟨w,hw,hb'⟩ := hb.probe_energy (Ω := ⟨ball 0 1,isOpen_ball⟩) (T i)
    suffices h' : ∀ y ∈ ball (0 : Source m) 1, ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) (1 - ‖y‖)),
        (∫ x in ball y r, ‖W1p.gradient w x‖ ^ 2) ≤ A * r ^ ((m : ℝ) - 2 + 2 * α) by
      obtain ⟨g,he,hl⟩ := h w A hA h'
      exact ⟨g,ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hδ1.le)
        (hw.symm.trans he),hl⟩
    intro y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hgrowth y hy] with r hr he
    refine (hb' (ball y r) ?_).trans he
    intro x hx
    apply mem_ball.mpr
    linarith [mem_ball.mp hx,hr.2,dist_triangle x y 0,dist_zero_right y]
  choose g he hl using hp
  exact dls_holder_of_dense_probes isOpen_ball hα T (denseRange_denseSeq _) f g he hl

/-- DLS 4.8 with the all-center hypothesis of 2.14. One a.e. representative
on the entire unit ball satisfies the estimates for every interior radius. -/
theorem dls_proposition_4_8_corrected (m : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ → ℝ, ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {Q : ℕ} (f : Source m → Sym E Q)
      (b : Fin m → Source m → ℝ) (A : ℝ),
      IsLeastSobolevBound (ball (0 : Source m) 1) 2 f b →
      (∀ y ∈ ball (0 : Source m) 1, ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) (1 - ‖y‖)),
        (∫ x in ball y r, ∑ j, (b j x)^2) ≤ A * r ^ ((m : ℝ) - 2 + 2 * α)) →
      f =ᵐ[volume.restrict (ball 0 1)] dlsEssentialRep f ∧
      ∀ δ ∈ Ioo (0 : ℝ) 1, 0 ≤ C δ ∧
        ∀ x ∈ ball (0 : Source m) δ, ∀ y ∈ ball (0 : Source m) δ,
          matchingDist (dlsEssentialRep f x) (dlsEssentialRep f y) ≤
            C δ * Real.sqrt A * dist x y ^ α := by
  choose! C hC h using fun δ (hd : δ ∈ Ioo (0 : ℝ) 1) =>
    dls_proposition_2_14_corrected.{u} m hα hd.1 hd.2
  refine ⟨C,?_⟩
  intro E _ _ _ Q f b A hb hg
  refine ⟨?_,fun δ hd => ⟨hC δ hd,(h δ hd f b A hb.1 hg).2⟩⟩
  let S := {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1}
  have hs : ball (0 : Source m) 1 ⊆ ⋃ q : S, ball 0 (q.val : ℝ) := by
    intro x hx
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (mem_ball.mp hx)
    exact mem_iUnion.mpr ⟨⟨q,dist_nonneg.trans_lt hq,hq'⟩,mem_ball.mpr hq⟩
  apply ae_restrict_of_ae_restrict_of_subset hs
  rw [ae_restrict_iUnion_iff]
  exact fun q => (h _ q.property f b A hb.1 hg).1

end LeanGeometry.QValued
