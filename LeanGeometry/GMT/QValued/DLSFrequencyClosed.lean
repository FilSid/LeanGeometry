module

public import LeanGeometry.GMT.QValued.DLSFrequencyTrace
import LeanGeometry.GMT.QValued.DLSEnergyDecayLocal
import LeanGeometry.GMT.QValued.DLSTheorem08
import LeanGeometry.GMT.QValued.DLSTraceBall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# Absolute continuity of the frequency up to both endpoints

Theorem 3.15 gives local absolute continuity on the positive-height interval.
The trace identifies the finite limit at its outer radius. Monotonicity makes
the derivative integrable on the whole interval, so the local integral
identities also give an absolutely continuous extension to the two endpoints.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Bornology
open scoped Topology
attribute [local instance] matchingMetric

private theorem extend_ac {R α β : ℝ} {I : ℝ → ℝ} (hR : 0 < R)
    (hac : ∀ s ∈ Ioo 0 R, ∀ t ∈ Ioo 0 R, AbsolutelyContinuousOnInterval I s t)
    (hm : MonotoneOn I (Ioo 0 R)) (ha : ∀ s ∈ Ioo 0 R, α ≤ I s)
    (h₀ : Tendsto I (𝓝[>] 0) (𝓝 α)) (h₁ : Tendsto I (𝓝[<] R) (𝓝 β)) :
    ∃ F : ℝ → ℝ, EqOn F I (Ioo 0 R) ∧ F 0 = α ∧ F R = β ∧
      MonotoneOn F (Icc 0 R) ∧ AbsolutelyContinuousOnInterval F 0 R := by
  obtain ⟨c,hc⟩ := nonempty_Ioo.mpr hR
  have hb (s) (hs : s ∈ Ioo 0 R) : I s ≤ β := by
    apply ge_of_tendsto h₁
    filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht
    exact hm hs ⟨hs.1.trans ht.1,ht.2⟩ ht.1.le
  let F (s : ℝ) := if s = 0 then α else if s = R then β else I s
  have he : EqOn F I (Ioo 0 R) := fun s hs => by simp [F,hs.1.ne',hs.2.ne]
  have hz : F 0 = α := by simp [F]
  have hr : F R = β := by simp [F,hR.ne']
  have hbound (s) (hs : s ∈ Icc 0 R) : F s ∈ Icc α β := by
    have hab := (ha c hc).trans (hb c hc)
    rcases hs.1.eq_or_lt with e | h
    · rw [← e,hz]
      exact left_mem_Icc.mpr hab
    rcases hs.2.eq_or_lt with e | h'
    · rw [e,hr]
      exact right_mem_Icc.mpr hab
    have ht : s ∈ Ioo 0 R := ⟨h,h'⟩
    rw [he ht]
    exact ⟨ha _ ht,hb _ ht⟩
  have hmono : MonotoneOn F (Icc 0 R) := by
    intro s hs t ht hst
    rcases hs.1.eq_or_lt with e | h
    · rw [← e,hz]
      exact (hbound t ht).1
    rcases ht.2.eq_or_lt with e | h'
    · rw [e,hr]
      exact (hbound s hs).2
    have hs' : s ∈ Ioo 0 R := ⟨h,hst.trans_lt h'⟩
    have ht' : t ∈ Ioo 0 R := ⟨h.trans_le hst,h'⟩
    rw [he hs',he ht']
    exact hm hs' ht' hst
  refine ⟨F,he,hz,hr,hmono,?_⟩
  have hmu : MonotoneOn F (uIcc 0 R) := by rwa [uIcc_of_le hR.le]
  let G (t : ℝ) := (∫ s in c..t, deriv F s) + F c
  have hc' : c ∈ uIcc 0 R := Icc_subset_uIcc (Ioo_subset_Icc_self hc)
  have hg : AbsolutelyContinuousOnInterval G 0 R :=
    (hmu.intervalIntegrable_deriv.absolutelyContinuousOnInterval_intervalIntegral hc').add
      (show AbsolutelyContinuousOnInterval (fun _ => F c) 0 R from
        contDiffOn_const.absolutelyContinuousOnInterval)
  have heq : EqOn G F (Ioo 0 R) := by
    intro t ht
    have h := (hac c hc t ht).congr (he.symm.mono (ordConnected_Ioo.uIcc_subset hc ht))
    simp [G,h.integral_deriv_eq_sub]
  have heq' {l : Filter ℝ} (hl : Ioo 0 R ∈ l) : G =ᶠ[l] I := by
    filter_upwards [hl] with s hs using (heq.trans he) hs
  have hcG := hg.continuousOn
  rw [uIcc_of_le hR.le] at hcG
  apply hg.congr
  rw [uIcc_of_le hR.le]
  intro t ht
  rcases ht.1.eq_or_lt with e | h
  · rw [← e,hz]
    have hlim : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) :=
      (hcG 0 (left_mem_Icc.mpr hR.le)).tendsto.mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hR) Ioo_subset_Icc_self))
    exact tendsto_nhds_unique_of_eventuallyEq hlim h₀ (heq' (Ioo_mem_nhdsGT hR))
  rcases ht.2.eq_or_lt with e | h'
  · rw [e,hr]
    have hlim : Tendsto G (𝓝[<] R) (𝓝 (G R)) :=
      (hcG R (right_mem_Icc.mpr hR.le)).tendsto.mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hR) Ioo_subset_Icc_self))
    exact tendsto_nhds_unique_of_eventuallyEq hlim h₁ (heq' (Ioo_mem_nhdsLT hR))
  exact heq ⟨h,h'⟩

variable {d n Q : ℕ} {Ω : Opens (Source (d+1))}
  {f : Source (d+1) → Sym (Source n) Q} {x : Source (d+1)} {R : ℝ}

/-- Theorem 3.15 with absolute continuity on the closed interval. The value
at zero is the limiting frequency and the value at the outer radius uses the
Sobolev trace. No pointwise data are required on the outer sphere. -/
theorem dls_theorem_3_15_closed (hb : IsBounded (Ω : Set (Source (d+1))))
    (hmin : IsDirMinimizing Ω f) (hcont : ContinuousOn f Ω)
    (hR : 0 < R) (hx : ball x R ⊆ (Ω : Set (Source (d+1)))) :
    (∃ r ∈ Ioo 0 R, ∀ y ∈ ball x r, f y = Sym.replicate Q 0) ∨
    ((∀ s ∈ Ioo 0 R, 0 < dlsHeight f x s ∧ 0 ≤ dlsFrequency f x s) ∧
      ∃ (g : Source (d+1) → Sym (Source n) Q) (F : ℝ → ℝ),
        HasSobolevTrace ⟨ball x R,isOpen_ball⟩ f g ∧ 0 < dlsHeight g x R ∧
        EqOn F (dlsFrequency f x) (Ioo 0 R) ∧
        MonotoneOn F (Icc 0 R) ∧ AbsolutelyContinuousOnInterval F 0 R ∧
        0 ≤ F 0 ∧ Tendsto (dlsFrequency f x) (𝓝[>] 0) (𝓝 (F 0)) ∧
        F R = dlsTraceFrequency f g x R ∧
        Tendsto (dlsFrequency f x) (𝓝[<] R) (𝓝 (F R))) := by
  rcases dls_theorem_3_15 hb hmin hcont hR hx with hz | ⟨hp,hac,hm,α,ha,hlo,h₀⟩
  · exact Or.inl hz
  have hball := hmin.mono_bounded (U:=⟨ball x R,isOpen_ball⟩) isBounded_ball hx
  obtain ⟨g,hg,_⟩ := (IsDLSLipschitzDomain.ball x R).trace_exists isBounded_ball hball.sobolev
  obtain ⟨s,hs⟩ := nonempty_Ioo.mpr hR
  obtain ⟨hpos,h₁,_⟩ := dls_corollary_3_18_trace hball (hcont.mono hx) hg
    (fun t ht => (hp t ht).1) hs
  obtain ⟨F,he,hz,hr,hmono,hac'⟩ := extend_ac hR hac hm hlo h₀ h₁
  refine Or.inr ⟨hp,g,F,hg,hpos,he,hmono,hac',?_,?_,hr,?_⟩
  · rwa [hz]
  · rwa [hz]
  · rwa [hr]

end LeanGeometry.QValued
