module

public import LeanGeometry.GMT.QValued.DLSApproxDiff
public import LeanGeometry.GMT.QValued.DLSTraceBall
import LeanGeometry.GMT.QValued.DLSApproxProbe
import Mathlib.Topology.Compactness.Lindelof

/-! # Localization of Lipschitz coincidence and least derivative bounds -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Asymptotics
open scoped ENNReal NNReal Pointwise
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {S T : Set (Source m)} {p : ℝ≥0∞}
  {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {b c : Fin m → Source m → ℝ}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

theorem IsWeakPartial.mono {u v : Source m → ℝ} {j : Fin m}
    (h : IsWeakPartial S u v j) (ht : T ⊆ S) : IsWeakPartial T u v j := by
  intro φ hφ hc hs
  have he (W : Set (Source m)) (hw : tsupport φ ⊆ W) :
      (∫ x in W, v x * φ x) = (∫ x, v x * φ x) ∧
      (∫ x in W, u x * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
        (∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single j 1)) :=
    ⟨setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (fun hm => hx (hw hm))]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun hm => hx (hw hm))])⟩
  rw [(he T hs).1,(he T hs).2,← (he S (hs.trans ht)).1,← (he S (hs.trans ht)).2]
  exact h φ hφ hc (hs.trans ht)

/-- Restricting to a smaller domain preserves the whole probe family. -/
theorem MemMetricSobolev.mono {E : Type*} [NormedAddCommGroup E] {u : Source m → Sym E Q}
    (hf : MemMetricSobolev S p u) (ht : T ⊆ S) : MemMetricSobolev T p u := by
  let : MeasurableSpace (Sym E Q) := borel _
  have hl := Measure.restrict_mono ht (le_refl (volume : Measure (Source m)))
  obtain ⟨hp,hm,a,ha⟩ := hf
  refine ⟨hp,hm.mono_measure hl,a,fun j =>
    ⟨(ha.1 j).1.mono_measure hl,ae_mono hl (ha.1 j).2⟩,fun t =>
      ⟨(ha.2 t).1.mono_measure hl,fun j => ?_⟩⟩
  obtain ⟨v,hv,hv',hd⟩ := (ha.2 t).2 j
  exact ⟨v,hv.mono_measure hl,hv'.mono ht,ae_mono hl hd⟩

/-- The least intrinsic partial derivatives are local on coincidence sets. -/
theorem IsLeastSobolevBound.ae_eq_on_eq (hb : Bornology.IsBounded (Ω : Set (Source m)))
    (hf : MemMetricSobolev Ω p f) (hg : MemMetricSobolev Ω p g)
    (hu : IsLeastSobolevBound Ω p f b) (hv : IsLeastSobolevBound Ω p g c) (j : Fin m) :
    ∀ᵐ x ∂μΩ, f x = g x → b j x = c j x := by
  let : ProperSpace (Sym (Source n) Q) := matching_properSpace
  let : Nonempty (Sym (Source n) Q) := ⟨f 0⟩
  let T := denseSeq (Sym (Source n) Q)
  obtain ⟨u,hu'⟩ := hf.exists_probeData hb T
  obtain ⟨v,hv'⟩ := hg.exists_probeData hb T
  filter_upwards [hu.ae_eq (hu'.least Ω.isOpen hb (denseRange_denseSeq _)) j,
    hv.ae_eq (hv'.least Ω.isOpen hb (denseRange_denseSeq _)) j,
    hu'.gap_zero_on_eq hb hv' j,
    (u (some j)).entry_sub_le_ae (v (some j))] with x hx hy he hd hfg
  rw [hx,hy]
  apply congrArg iSup
  funext i
  exact congrArg abs (sub_eq_zero.mp (abs_nonpos_iff.mp ((hd i).trans_eq (he hfg))))

/-- A local a.e. principle on arbitrary open sets. It is enough to prove
the assertion at coincidence points with each globally Lipschitz map,
with a null exceptional set allowed to depend on that map. -/
theorem MemMetricSobolev.ae_of_lipschitz_coincidences (hf : MemMetricSobolev Ω p f)
    {P : Source m → Prop} (h : ∀ (g : Source m → Sym (Source n) Q) (K : ℝ≥0),
      LipschitzWith K g → ∀ᵐ x ∂μΩ, f x = g x → P x) : ∀ᵐ x ∂μΩ, P x := by
  cases m with
  | zero =>
    have hl : LipschitzWith 0 f := LipschitzWith.of_dist_le_mul fun x y => by
      simp [Subsingleton.elim x y]
    exact (h f 0 hl).mono fun _ hh => hh rfl
  | succ k =>
    by_cases hQ : 0 < Q
    · choose r hr hs using fun y : Ω => Metric.isOpen_iff.mp Ω.isOpen y.1 y.2
      let U (y : Ω) := ball y.1 (r y)
      obtain ⟨I,hI,hsub⟩ := (HereditarilyLindelofSpace.isLindelof (Ω : Set (Source (k+1)))).elim_countable_subcover
        U (fun _ => isOpen_ball)
          (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩)
      apply ae_restrict_of_ae_restrict_of_subset hsub
      apply (ae_restrict_biUnion_iff U hI P).mpr
      intro y _
      obtain ⟨g,K,hg,he⟩ := dls_lipschitz_coincidences isBounded_ball
        (IsDLSLipschitzDomain.ball y.1 (r y)) hQ (hf.mono (hs y))
      have H := ae_all_iff.mpr fun i =>
        ae_restrict_of_ae_restrict_of_subset (hs y) (h (g i) (K i) (hg i))
      filter_upwards [he,H] with x hx h'
      obtain ⟨i,hi⟩ := hx
      exact h' i hi
    have hQ' := Nat.eq_zero_of_not_pos hQ
    subst Q
    have hl : LipschitzWith 0 f := LipschitzWith.of_dist_le_mul fun x y => by
      have he : f x = f y := by
        apply Subtype.ext
        rw [← ofFn_sheets (f x),← ofFn_sheets (f y),Subsingleton.elim (sheets (f x)) (sheets (f y))]
      simp [he]
    exact (h f 0 hl).mono fun _ hh => hh rfl

end LeanGeometry.QValued
