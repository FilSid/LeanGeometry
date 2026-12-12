module

public import LeanGeometry.GMT.QValued.DLSMinCompactData
import LeanGeometry.GMT.QValued.DLSWeakProbe
import LeanGeometry.GMT.QValued.DLSLowerSemicontinuity

/-! # Lower semicontinuity on measurable parts

The boundary of an interior open set can have positive volume. Testing
weak limits of the least directional bounds against the indicator of a
measurable part gives a lower estimate that includes the boundary.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace Bornology
open scoped Topology ENNReal NNReal
attribute [local instance] matchingMetric

variable {m n Q : ℕ}
local notation "X" => Source m
local notation "Z" => Sym (Source n) Q
variable {Ω U : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
    {u : ℕ → Source m → Sym (Source n) Q}
    {b c : Fin m → Source m → ℝ} {A : Set (Source m)}
local notation "μΩ" => volume.restrict (Ω : Set X)

private theorem weak_bounds_subseq {B : ℕ → Fin m → Lp ℝ 2 μΩ}
    {C : ℝ} (h : ∀ k j, ‖B k j‖ ≤ C) :
    ∃ (σ : ℕ → ℕ) (v : Fin m → Lp ℝ 2 μΩ), StrictMono σ ∧
      ∀ j, Tendsto (fun k => toWeakSpace ℝ _ (B (σ k) j)) atTop (𝓝 (toWeakSpace ℝ _ (v j))) := by
  have aux (s : Finset (Fin m)) : ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j ∈ s,
      ∃ b : Lp ℝ 2 μΩ,
        Tendsto (fun k => toWeakSpace ℝ _ (B (σ k) j)) atTop (𝓝 (toWeakSpace ℝ _ b)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨σ,hσ,hs⟩ := ih
      obtain ⟨τ,v,hτ,hv⟩ := dls_l2_weak_subseq
        (F := fun k => B (σ k) i) ⟨C,fun k => h (σ k) i⟩
      refine ⟨σ ∘ τ,hσ.comp hτ,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨v,hv⟩
      · obtain ⟨c,hc⟩ := hs j hj
        exact ⟨c,hc.comp hτ.tendsto_atTop⟩
  obtain ⟨σ,hσ,hs⟩ := aux Finset.univ
  choose v hv using fun j => hs j (Finset.mem_univ j)
  exact ⟨σ,v,hσ,hv⟩

private theorem test_measurable {F : ℕ → X → ℝ} {v : Lp ℝ 2 μΩ}
    (hF : ∀ k, MemLp (F k) 2 μΩ)
    (hw : Tendsto (fun k => toWeakSpace ℝ _ ((hF k).toLp _)) atTop
      (𝓝 (toWeakSpace ℝ _ v))) {φ : X → ℝ} (hφ : MemLp φ 2 μΩ)
    (hA : MeasurableSet A) (hs : A ⊆ (Ω : Set X)) :
    Tendsto (fun k => ∫ x in A, F k x * φ x) atTop (𝓝 (∫ x in A, v x * φ x)) := by
  have ht := dls_weak_integral_mul hw (hφ.indicator hA.nullMeasurableSet)
  have hi (p : X → ℝ) : (∫ x in (Ω : Set X), p x * A.indicator φ x) =
      ∫ x in A, p x * φ x := by
    simp_rw [← indicator_mul_right,setIntegral_indicator hA,inter_eq_right.mpr hs]
  rw [hi] at ht
  refine ht.congr' (.of_forall fun k => ?_)
  rw [hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs (hF k).coeFn_toLp]
    with x hx using congrArg (· * φ x) hx

private theorem lower_of_weak {B : ℕ → Fin m → X → ℝ} {v : Fin m → Lp ℝ 2 μΩ}
    (hB : ∀ k, IsLeastSobolevBound Ω 2 (u k) (B k))
    (hw : ∀ j, Tendsto (fun k => toWeakSpace ℝ _ (((hB k).1.1 j).1.toLp _)) atTop
      (𝓝 (toWeakSpace ℝ _ (v j)))) (hv : IsSobolevBound Ω 2 f (fun j x => v j x))
    (hb : IsLeastSobolevBound Ω 2 f b) (hA : MeasurableSet A) (hs : A ⊆ (Ω : Set X))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, dlsEnergyOn b A < dlsEnergyOn (B k) A + ε := by
  have hi := Measure.restrict_mono hs (le_refl (volume : Measure X))
  have hb' (j) := (hb.1.1 j).1.mono_measure hi
  have hB' (k j) := ((hB k).1.1 j).1.mono_measure hi
  have hl : dlsEnergyOn b A ≤ ∑ j, ∫ x in A, v j x * b j x := by
    rw [dlsEnergyOn,integral_finsetSum _ fun j _ => (hb' j).integrable_sq]
    refine Finset.sum_le_sum fun j _ => integral_mono_ae (hb' j).integrable_sq
      (((Lp.memLp (v j)).mono_measure hi).integrable_mul (hb' j)) ?_
    filter_upwards [ae_mono hi (hb.2 _ hv j),ae_mono hi (hb.1.1 j).2] with x hx hx'
    exact (sq _).trans_le (mul_le_mul_of_nonneg_right hx hx')
  have ht := tendsto_finsetSum Finset.univ fun j _ =>
    test_measurable (fun k => ((hB k).1.1 j).1) (hw j) (hb.1.1 j).1 hA hs
  filter_upwards [ht.eventually (lt_mem_nhds (show dlsEnergyOn b A - ε/2 <
    ∑ j, ∫ x in A, v j x * b j x from by linarith))] with k hk
  have hu : 2 * (∑ j, ∫ x in A, B k j x * b j x) ≤ dlsEnergyOn (B k) A + dlsEnergyOn b A := by
    rw [dlsEnergyOn,dlsEnergyOn,integral_finsetSum _ fun j _ => (hB' k j).integrable_sq,
      integral_finsetSum _ fun j _ => (hb' j).integrable_sq,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have hip : IntegrableOn (fun x => B k j x * b j x) A :=
      (hB' k j).integrable_mul (hb' j)
    rw [← integral_const_mul,← integral_add (hB' k j).integrable_sq (hb' j).integrable_sq]
    exact integral_mono (hip.const_mul _) ((hB' k j).integrable_sq.add (hb' j).integrable_sq)
      fun x => by dsimp; nlinarith [sq_nonneg (B k j x - b j x)]
  change dlsEnergyOn b A - ε / 2 < ∑ j, ∫ x in A, B k j x * b j x at hk
  linarith


/-- Lower semicontinuity on all measurable subsets, even when their
boundaries have positive measure. -/
theorem DLSWeakConvergence.energy_lower (h : DLSWeakConvergence Ω 2 u f)
    (hΩ : IsBounded (Ω : Set X)) {B : ℕ → Fin m → X → ℝ} {M : ℝ}
    (hB : ∀ k, IsLeastSobolevBound Ω 2 (u k) (B k))
    (hM : ∀ k, dlsEnergyOn (B k) Ω ≤ M)
    (hb : IsLeastSobolevBound Ω 2 f b) (hA : MeasurableSet A) (hs : A ⊆ (Ω : Set X))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, dlsEnergyOn b A < dlsEnergyOn (B k) A + ε := by
  by_contra hn
  choose ψ hψ hp using frequently_atTop.mp (not_eventually.mp hn)
  have ht : Tendsto ψ atTop atTop := tendsto_atTop_mono hψ tendsto_id
  let W (k : ℕ) (j : Fin m) := ((hB k).1.1 j).1.toLp _
  have he (k j) : (W k j : X → ℝ) =ᵐ[μΩ] B k j := ((hB k).1.1 j).1.coeFn_toLp
  have hw (k j) : ‖W k j‖ ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    have hi := ((hB k).1.1 j).1
    rw [show W k j = hi.toLp _ from rfl,Lp.norm_toLp,← dls_integral_sq_eq_eLpNorm hi]
    refine le_trans ?_ (hM k)
    exact integral_mono hi.integrable_sq (hB k).1.integrable_density fun x =>
      Finset.single_le_sum (f:=fun i => (B k i x)^2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)
  obtain ⟨σ,v,hσ,hv⟩ := weak_bounds_subseq (Ω:=Ω) (B:=fun k => W (ψ k))
    (fun k j => hw (ψ k) j)
  let τ := ψ ∘ σ
  have ht' : Tendsto τ atTop atTop := ht.comp hσ.tendsto_atTop
  have hprobe (T : Z) (j : Fin m) : ∃ g : X → ℝ, MemLp g 2 μΩ ∧
      IsWeakPartial Ω (fun x => matchingDist (f x) T) g j ∧ ∀ᵐ x ∂μΩ, |g x| ≤ v j x := by
    have hu (k : ℕ) := ((hB (τ k)).1.2 T).1
    have hf := (hb.1.2 T).1
    refine dls_weak_probe_closed Ω.isOpen hΩ hu hf
      (dls_probe_tendsto hu hf (h.2.2.1.comp ht')) (hv j)
      ⟨_,fun k => hw (τ k) j⟩ (fun k => ?_)
    obtain ⟨g,hg,hg',hd⟩ := ((hB (τ k)).1.2 T).2 j
    refine ⟨g,hg,hg',?_⟩
    filter_upwards [hd,he (τ k) j] with x hx hx' using hx.trans_eq hx'.symm
  have hw' : IsSobolevBound Ω 2 f (fun j x => v j x) := by
    refine ⟨fun j => ⟨Lp.memLp _,?_⟩,fun T => ⟨(hb.1.2 T).1,hprobe T⟩⟩
    obtain ⟨g,_,_,hg⟩ := hprobe (f 0) j
    filter_upwards [hg] with x hx using (abs_nonneg (g x)).trans hx
  obtain ⟨k,hk⟩ := (lower_of_weak (B:=B ∘ τ) (u:=u ∘ τ) (fun k => hB (τ k))
    hv hw' hb hA hs hε).exists
  exact hp (σ k) hk

end LeanGeometry.QValued
