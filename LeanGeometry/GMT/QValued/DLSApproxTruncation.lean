module

public import LeanGeometry.GMT.QValued.DLSApproxProbe
public import LeanGeometry.GMT.QValued.DLSWhitneyExtension
import LeanGeometry.GMT.QValued.DistanceProbes

/-! # Intrinsic Lipschitz truncation for DLS (4.7)

All the distance probes are cut off on the same maximal superlevel set.
When the remaining set has small measure the zero map suffices.
The Lipschitz extension multiplier is independent of the target dimension.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Metric Set Topology Module TopologicalSpace
open TauCeti
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {p : ℝ≥0∞} {Ω : Opens (Source m)}
    {T : ℕ → Sym (Source n) Q} {u v : DLSProbeData (Ω : Set (Source m)) p}
    {f g : Source m → Sym (Source n) Q}

/-- The exceptional set for the ambient maximal function of |Df| extended by zero. -/
@[expose] def dlsMaximalBad {Ω : Set (Source m)} (u : DLSProbeData Ω p) (t : ℝ≥0) :
    Set (Source m) :=
  {x | t < maximalFunction volume (Ω.indicator (dlsDerivativeSize u)) x}

/-- The G-valued Lipschitz bound on any sufficiently large good set.
All probe representatives are fixed simultaneously before the level t is chosen. -/
theorem dls_good_lip {k : ℕ} {Ω : Opens (Source (k+1))}
    (hb : Bornology.IsBounded (Ω : Set (Source (k+1))))
    (hc : IsPreconnected (Ω : Set (Source (k+1)))) (h : HasDLSBoundaryCharts Ω) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∃ C : ℝ≥0, ∀ (n Q : ℕ) (p : ℝ≥0∞)
      (T : ℕ → Sym (Source n) Q), DenseRange T →
      ∀ (f : Source (k+1) → Sym (Source n) Q)
        (u : DLSProbeData (Ω : Set (Source (k+1))) p), RepresentsDLSMap T f u →
      ∀ t : ℝ≥0, volume (dlsMaximalBad u t) < η →
        ∃ A : Set (Source (k+1)), A ⊆ Ω ∧
          volume.restrict (Ω : Set (Source (k+1))) Aᶜ ≤ volume (dlsMaximalBad u t) ∧
          LipschitzOnWith (C*t) f A := by
  obtain ⟨η,hη,C,hC,H⟩ := dls_hajlasz_cover hb hc h
  let D := volume.real (ball (0 : Source (k+1)) 1)
  have hD : 0 ≤ D := measureReal_nonneg
  refine ⟨η,hη,⟨C*D,by positivity⟩,fun n Q p T hT f u hf t ht => ?_⟩
  let ν := volume.restrict (Ω : Set (Source (k+1)))
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  choose w hw hg using hf.probe_one_le hb hT
  obtain ⟨S,hS,hs,hLip⟩ := H w
  let A := {x | x ∈ S ∧ (∀ i, W1p.value (w i) x = matchingDist (f x) (T i)) ∧
    x ∉ dlsMaximalBad u t}
  have hA : A ⊆ S := fun _ hx => hx.1
  have hm : ν Aᶜ ≤ volume (dlsMaximalBad u t) := by
    refine le_trans ?_ (Measure.restrict_le_self (μ := volume) (s := (Ω : Set (Source (k+1))))
      (dlsMaximalBad u t))
    apply measure_mono_ae
    filter_upwards [hs,ae_all_iff.mpr hw] with x hx hx'
    exact fun hn => by_contra fun hn' => hn ⟨hx,hx',hn'⟩
  have H' := hLip A hA (hm.trans_lt ht) (D*t) (by positivity)
    (fun x hx i => dls_local_gradient_of_maximal hb ((Lp.memLp _).integrable hf.1.1)
      (hg i) (le_of_not_gt hx.2.2))
  refine ⟨A,hA.trans hS,hm,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  refine (matchingDist_le_iff_probes T hT _ _ _).mpr fun i => ?_
  rw [← hx.2.1 i,← hy.2.1 i]
  change _ ≤ C * D * (t : ℝ) * dist x y
  rw [mul_assoc C]
  exact H' i x hx y hy

/-- Actual exceptional set, restricted to the domain when its measure is taken. -/
@[expose] def dlsMismatch (f g : Source m → Sym (Source n) Q) : Set (Source m) :=
  {x | f x ≠ g x}

/-- Lipschitz truncation independent of the target dimension, with the
extra alternative needed to bound the value term in the Sobolev metric. -/
theorem dls_truncation {k : ℕ} {Ω : Opens (Source (k+1))}
    (hb : Bornology.IsBounded (Ω : Set (Source (k+1))))
    (hc : IsConnected (Ω : Set (Source (k+1)))) (h : HasDLSBoundaryCharts Ω)
    (Q : ℕ) (hQ : 0 < Q) :
    ∃ C A : ℝ≥0, 1 ≤ C ∧ 1 ≤ A ∧ ∀ (n : ℕ) (p : ℝ≥0∞)
      (T : ℕ → Sym (Source n) Q), DenseRange T →
      ∀ (f : Source (k+1) → Sym (Source n) Q)
        (u : DLSProbeData (Ω : Set (Source (k+1))) p), RepresentsDLSMap T f u →
      ∀ t : ℝ≥0, ∃ g : Source (k+1) → Sym (Source n) Q, LipschitzWith (C*t) g ∧
        volume.restrict (Ω : Set (Source (k+1))) (dlsMismatch f g) ≤
          (A : ℝ≥0∞) * volume (dlsMaximalBad u t) ∧
        (g = (fun _ => Sym.replicate Q 0) ∨
          volume.restrict (Ω : Set (Source (k+1))) (dlsMismatch f g) <
            volume (Ω : Set (Source (k+1))) / 2) := by
  obtain ⟨η,hη,C,H⟩ := dls_good_lip hb hc.isPreconnected h
  obtain ⟨K,_,hK⟩ := dls_theorem_1_7 (k+1) Q hQ
  let V := volume (Ω : Set (Source (k+1)))
  let δ := min η (V/2)
  let A := max 1 (V/δ).toNNReal
  have h0 : 0 < V := Ω.isOpen.measure_pos volume hc.nonempty
  have hV : V ≠ ∞ := hb.measure_lt_top.ne
  have hδ : 0 < δ := lt_min hη (ENNReal.half_pos h0.ne')
  have hδV : δ ≤ V := (min_le_right _ _).trans ENNReal.half_le_self
  have hA : 1 ≤ A := le_max_left _ _
  refine ⟨max 1 (K*C),A,le_max_left _ _,hA,fun n p T hT f u hf t => ?_⟩
  rcases lt_or_ge (volume (dlsMaximalBad u t)) δ with ht|ht
  · obtain ⟨S,_,hS,hl⟩ := H n Q p T hT f u hf t (ht.trans_le (min_le_left _ _))
    obtain ⟨g,hg,he,_⟩ := hK n S f (C*t) hl
    have hm := (measure_mono (show dlsMismatch f g ⊆ Sᶜ from
      fun x hx hxS => hx (he hxS))).trans hS
    refine ⟨g,hg.weaken ?_,hm.trans (le_mul_of_one_le_left' (by exact_mod_cast hA)),
      Or.inr (hm.trans_lt (ht.trans_le (min_le_right _ _)))⟩
    rw [← mul_assoc]
    exact mul_le_mul_left (le_max_right _ _) _
  · refine ⟨fun _ => Sym.replicate Q 0,LipschitzWith.const' _,?_,Or.inl rfl⟩
    have hrat : V/δ ≤ A := by
      rw [← ENNReal.coe_toNNReal (ENNReal.div_ne_top hV hδ.ne')]
      exact_mod_cast (show (V/δ).toNNReal ≤ A from le_max_right _ _)
    refine (measure_mono (subset_univ _)).trans ?_
    rw [Measure.restrict_apply_univ]
    exact ((ENNReal.div_le_iff hδ.ne' (ne_top_of_le_ne_top hV hδV)).mp hrat).trans
      (mul_le_mul_right ht _)

end LeanGeometry.QValued
