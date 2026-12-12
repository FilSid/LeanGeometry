module

public import LeanGeometry.GMT.QValued.DLSBarycenterFactors
import LeanGeometry.GMT.QValued.DLSWhiteEnergy
import LeanGeometry.GMT.QValued.DLSProbeGradient
import LeanGeometry.GMT.QValued.HirschRetraction

/-! # From a single sheet to scalar Dirichlet problems

DLS Lemma 3.23. Coordinate Sobolev elements for a one-sheet map give
its precise energy and trace, in terms of the scalar weak gradients
and the bounded linear trace operator.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Bornology Set TauCeti
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

/-- The inverse isometry to the one-sheet inclusion. -/
@[expose] def dlsOne {E : Type*} (T : Sym E 1) : E := sheets T 0

theorem dlsOne_isometry {E : Type*} [NormedAddCommGroup E] :
    Isometry (dlsOne (E := E)) := by
  apply Isometry.of_dist_eq
  intro x y
  unfold dlsOne
  rw [← matchingDist_one_replicate,dls_singleton_eq,dls_singleton_eq]
  rfl

variable {m n : ℕ} {Ω : Opens (Source (m+1))}
local notation "X" => Source (m+1)
local notation "Y" => Sym (Source n) 1
local notation "W" => W1p volume Ω 2
local notation "𝓥" => volume.restrict (Ω : Set X)
local notation "ν" => dlsBoundaryMeasure Ω
variable {f a : Source (m+1) → Sym (Source n) 1} {w : Fin n → W1p volume Ω 2}

/-- The coordinate representatives of a single sheet. -/
@[expose] def DLSOneLift (f : Source (m+1) → Sym (Source n) 1)
    (w : Fin n → W1p volume Ω 2) : Prop :=
  ∀ i, (W1p.valueL (w i) : X → ℝ) =ᵐ[𝓥] fun x => dlsOne (f x) i

theorem DLSOneLift.unique {v : Fin n → W} (hw : DLSOneLift f w)
    (hv : DLSOneLift f v) : w = v :=
  funext fun i => W1p.ext_value (by
    rw [← W1p.valueL_apply,← W1p.valueL_apply]
    exact Lp.ext ((hw i).trans (hv i).symm))

theorem dls_one_lift_exists (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    (hf : MemMetricSobolev Ω 2 f) : ∃ w : Fin n → W, DLSOneLift f w := by
  obtain ⟨b,hb',_⟩ := h.trace_exists hb hf
  have hi := dlsOne_isometry (E := Source n)
  choose w hw _ using (dls_proposition_2_10_embedding_two h hb hf hi.lipschitzWith hi.injective).mp hb'
  exact ⟨w,hw⟩

set_option maxHeartbeats 480000 in
/-- The energy of a single sheet is the sum of the squared L² norms
of its coordinate gradients. -/
theorem DLSOneLift.energy (hw : DLSOneLift f w) (hb : IsBounded (Ω : Set X)) :
    HasDirichletEnergy Ω f (∑ i, ‖W1p.gradient (w i)‖ ^ 2) := by
  let G (j : Fin (m+1)) (x : X) : Source n :=
    WithLp.toLp 2 (fun i => W1p.gradient (w i) x j)
  have hG : DLSVectorGradient Ω 2 (dlsOne ∘ f) G := by
    apply dls_vectorGradient_of_coordinates (by norm_num)
    intro i
    refine ⟨(Lp.memLp _).ae_eq (hw i),fun j => ⟨?_,dls_weakPartial_of_w1p (w i) ?_ j⟩⟩
    · exact (Lp.memLp (W1p.gradient (w i))).mono
        ((PiLp.continuous_apply 2 (fun _ : Fin (m+1) => ℝ) j).comp_aestronglyMeasurable
          (Lp.memLp (W1p.gradient (w i))).aestronglyMeasurable)
        (.of_forall fun x => PiLp.norm_apply_le (W1p.gradient (w i) x) j)
    · rw [← W1p.valueL_apply]
      exact hw i
  have hi := dlsOne_isometry (E := Source n)
  have hf := (dls_sobolev_iff_vectorGradient (Ω := Ω) (f := f) hb (by norm_num : (1:ℝ≥0∞) ≤ 2)
    hi.lipschitzWith (C := 1) (fun x y => by rw [hi.dist_eq,NNReal.coe_one,one_mul])).mpr ⟨G,hG⟩
  obtain ⟨b,hb'⟩ := hf.exists_least_bound Ω.isOpen hb
  have he := dls_white_partial_eq hb hf.1 hi.injective hi.lipschitzWith
    (fun x => ⟨1,zero_lt_one,fun y _ => hi.dist_eq x y⟩) hb' hG
  refine ⟨hf,b,hb',?_⟩
  simp_rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  rw [← integral_finsetSum _ (fun i _ => (MeasureTheory.Lp.memLp (TauCeti.W1p.gradient (w i))).norm.integrable_sq)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr he] with x hx
  simp only [hx,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_comm

/-- Trace identity for every coordinate, with no regularity assumption
on the proposed boundary map. -/
theorem DLSOneLift.trace (hw : DLSOneLift f w)
    (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X)) :
    HasSobolevTrace Ω f a ↔ ∀ i, (dlsScalarTrace h hb (w i) : X → ℝ) =ᵐ[ν]
      fun x => dlsOne (a x) i := by
  have hi := dlsOne_isometry (E := Source n)
  rw [dls_proposition_2_10_embedding_two h hb (hw.energy hb).1 hi.lipschitzWith hi.injective]
  refine ⟨fun ht i => ?_,fun ht i => ⟨w i,hw i,ht i⟩⟩
  obtain ⟨u,hu,ht'⟩ := ht i
  have he : w i = u := W1p.ext_value (by
    rw [← W1p.valueL_apply,← W1p.valueL_apply]
    exact Lp.ext ((hw i).trans hu.symm))
  rwa [he]

/-- Every tuple of Sobolev elements defines a one-sheet competitor. -/
theorem dls_one_lift_realize (w : Fin n → W) : ∃ f, DLSOneLift f w := by
  let v (x : X) : Source n := WithLp.toLp 2 fun i => W1p.valueL (w i) x
  refine ⟨fun x => Sym.replicate 1 (v x),fun i => ?_⟩
  filter_upwards with x
  rw [dlsOne,dls_singleton_value]

end LeanGeometry.QValued
