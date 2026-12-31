module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitLinePower
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Ring

/-! # The descended orbit line power on the ordinary circle quotient

Use all the uniformizing charts of a fixed level. Their images in the
ordinary orbit space are the base sets of the trivializations of a complex
line bundle. A common exponent killing the stabilizers gives continuous
linear coordinate changes there. The powered squared frame norms give a
positive Hermitian inner product on each fiber, continuous in these charts.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter MulAction Bundle
open scoped ContDiff Manifold Topology ComplexConjugate

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    (hw : IsPositiveForm w) (u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0)
    (t : ℝ)
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun b : X ↦ g • b))
    {N : ℕ} (hN : ∀ (p : hw.circleLevel u hgen t) (g : Circle), g • p = p → g ^ N = 1)
    (hcharts : ∀ x : hw.circleLevel u hgen t, Nonempty (hw.CircleQuotientChart u hgen t x))

local notation "L" => (hw.circleLevel u hgen t)
local notation "Q" => (orbitRel.Quotient Circle L)
local notation "Idx" => (Σ x : L, hw.CircleQuotientChart u hgen t x)

/-- The continuous complex line determined by the powered transitions.
An orbit representative is used only for the preferred trivialization.
Every quotient chart occurs in the bundle atlas. -/
@[expose] noncomputable def orbitLineBundleCore : VectorBundleCore ℂ Q ℂ Idx where
  baseSet i := i.2.V
  isOpen_baseSet i := i.2.isOpen_V
  indexAt q := ⟨q.out, Classical.choice (hcharts q.out)⟩
  mem_baseSet_at q := by
    have h := (Classical.choice (hcharts q.out)).mem_V
    rw [q.out_eq] at h
    exact h
  coordChange i j q := ContinuousLinearMap.mul ℂ ℂ (i.2.orbitLineTransition j.2 N q)
  coordChange_self i q hq v := by
    rw [ContinuousLinearMap.mul_apply', i.2.orbitLineTransition_self hN hq, one_mul]
  continuousOn_coordChange i j :=
    (ContinuousLinearMap.mul ℂ ℂ).continuous.comp_continuousOn
      (i.2.continuousOn_orbitLineTransition j.2 hN hh)
  coordChange_comp i j k q hq v := by
    simp only [ContinuousLinearMap.mul_apply', ← mul_assoc,
      i.2.orbitLineTransition_cocycle j.2 k.2 hN hq.1.1 hq.1.2 hq.2]

local notation "Z" => (hw.orbitLineBundleCore u hgen t hh hN hcharts)

theorem orbitLineBundleCore_baseSet (i : Idx) : ((Z).localTriv i).baseSet = i.2.V := rfl

/-- The transition of the actual local trivializations is multiplication
by the scalar on the orbit space. -/
theorem orbitLineBundleCore_coordChangeL (i j : Idx) {q : Q} (hq : q ∈ i.2.V ∩ j.2.V) (v : ℂ) :
    ((Z).localTriv i).coordChangeL ℂ ((Z).localTriv j) q v =
      i.2.orbitLineTransition j.2 N q * v :=
  (Z).localTriv_coordChange_eq i j hq v

theorem finrank_orbitLineBundleCore_fiber (q : Q) : Module.finrank ℂ ((Z).Fiber q) = 1 :=
  Module.finrank_self ℂ

@[instance_reducible] private noncomputable def weightedInner (a : ℝ) (ha : 0 < a) :
    InnerProductSpace.Core ℂ ℂ where
  inner v w := (a : ℂ) * (conj v * w)
  conj_inner_symm v w := by rw [map_mul, map_mul, Complex.conj_ofReal, starRingEnd_self_apply,
    mul_comm w]
  re_inner_nonneg v := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul]
    exact mul_nonneg ha.le (Complex.normSq_nonneg _)
  add_left v w z := by rw [map_add, add_mul, mul_add]
  smul_left v w c := by rw [smul_eq_mul, map_mul, mul_assoc, mul_left_comm]
  definite v hv := by
    have h := (mul_eq_zero.mp hv).resolve_left (Complex.ofReal_ne_zero.mpr ha.ne')
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_eq_zero, Complex.normSq_eq_zero] at h
    exact h

/-- Positive Hermitian form on the fiber over an orbit, conjugate linear
in its first argument. The weight uses the preferred chart at that orbit. -/
@[instance_reducible] noncomputable def orbitLineHermitian (q : Q) :
    InnerProductSpace.Core ℂ ((Z).Fiber q) :=
  weightedInner _ (((Z).indexAt q).2.orbitLinePowerMetric_pos N q)

local notation "H" => (hw.orbitLineHermitian u hgen t hh hN hcharts)

/-- Every trivialization recovers its own powered frame weight. This
identity also holds for the chosen total extensions of the chart maps. -/
theorem orbitLineHermitian_eq (i : Idx) (q : Q) (v w : (Z).Fiber q) :
    (H q).inner v w = (i.2.orbitLinePowerMetric N q : ℂ) *
      (conj ((Z).localTriv i ⟨q, v⟩).2 * ((Z).localTriv i ⟨q, w⟩).2) := by
  let j := (Z).indexAt q
  let a : ℂ := v
  let b : ℂ := w
  change (j.2.orbitLinePowerMetric N q : ℂ) * (conj a * b) =
    (i.2.orbitLinePowerMetric N q : ℂ) *
      (conj (j.2.orbitLineTransition i.2 N q * a) *
        (j.2.orbitLineTransition i.2 N q * b))
  rw [j.2.orbitLinePowerMetric_transition i.2, Complex.ofReal_mul, Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self, map_mul]
  ring

/-- The Hermitian pairing is continuous on pairs of vectors over a common
base point, tested on arbitrary continuous families in the total space. -/
theorem continuous_orbitLineHermitian {S : Type*} [TopologicalSpace S] {b : S → Q}
    {v₁ v₂ : ∀ s, (Z).Fiber (b s)}
    (hv : Continuous (fun s ↦ (⟨b s, v₁ s⟩ : (Z).TotalSpace)))
    (hw' : Continuous (fun s ↦ (⟨b s, v₂ s⟩ : (Z).TotalSpace))) :
    Continuous (fun s ↦ (H (b s)).inner (v₁ s) (v₂ s)) := by
  rw [continuous_iff_continuousAt]
  intro x
  let i := (Z).indexAt (b x)
  have hi : b x ∈ i.2.V := (Z).mem_baseSet_at _
  have hb : Continuous b := (Z).continuous_proj.comp hv
  have hm := (i.2.continuousOn_orbitLinePowerMetric N).continuousAt (i.2.isOpen_V.mem_nhds hi)
  have ht (f : ∀ s, (Z).Fiber (b s))
      (hf : Continuous (fun s ↦ (⟨b s, f s⟩ : (Z).TotalSpace))) :
      ContinuousAt (fun s ↦ ((Z).localTriv i ⟨b s, f s⟩).2) x := by
    have hs : (⟨b x, f x⟩ : (Z).TotalSpace) ∈ ((Z).localTriv i).source :=
      ((Z).mem_localTriv_source i _).mpr hi
    exact ((((Z).localTriv i).continuousOn.continuousAt
      (((Z).localTriv i).open_source.mem_nhds hs)).comp_of_eq (hf.continuousAt (x := x)) rfl).snd
  simp_rw [hw.orbitLineHermitian_eq u hgen t hh hN hcharts i]
  exact (Complex.continuous_ofReal.continuousAt.comp (hm.comp hb.continuousAt)).mul
    ((Complex.continuous_conj.continuousAt.comp (ht v₁ hv)).mul (ht v₂ hw'))

/-- Continuous squared Hermitian norm on the total space of the descended line. -/
noncomputable def orbitLineNormSq : C((Z).TotalSpace, ℝ) where
  toFun p := ((H p.1).inner p.2 p.2).re
  continuous_toFun := by
    have hc : Continuous (fun p : (Z).TotalSpace ↦ (⟨p.1, p.2⟩ : (Z).TotalSpace)) := continuous_id
    have h := hw.continuous_orbitLineHermitian u hgen t hh hN hcharts
      (S := (Z).TotalSpace) (b := fun p ↦ p.1) (v₁ := fun p ↦ p.2) (v₂ := fun p ↦ p.2) hc hc
    exact Complex.continuous_re.comp h

theorem orbitLineNormSq_eq_re_inner (p : (Z).TotalSpace) :
    hw.orbitLineNormSq u hgen t hh hN hcharts p = ((H p.1).inner p.2 p.2).re := by rfl

/-- In every chart the squared norm is the powered squared frame norm
times the squared modulus of the local fiber coordinate. -/
theorem orbitLineNormSq_eq (i : Idx) (p : (Z).TotalSpace) :
    hw.orbitLineNormSq u hgen t hh hN hcharts p =
      i.2.orbitLinePowerMetric N p.1 * ‖((Z).localTriv i p).2‖ ^ 2 := by
  rw [hw.orbitLineNormSq_eq_re_inner,
    hw.orbitLineHermitian_eq u hgen t hh hN hcharts i, ← Complex.normSq_eq_conj_mul_self,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.sq_norm]

theorem orbitLineNormSq_pos {q : Q} {v : (Z).Fiber q} (hv : v ≠ 0) :
    0 < hw.orbitLineNormSq u hgen t hh hN hcharts ⟨q, v⟩ := by
  rw [hw.orbitLineNormSq_eq u hgen t hh hN hcharts ((Z).indexAt q), (Z).localTrivAt_def,
    (Z).localTrivAt_apply_mk q v]
  let a : ℂ := v
  have ha : a ≠ 0 := hv
  exact mul_pos (((Z).indexAt q).2.orbitLinePowerMetric_pos N q)
    (sq_pos_of_pos (norm_pos_iff.mpr ha))

/-- Pulling back the metric by a uniformizing chart and expressing the
fiber in its own coordinates recovers the original powered metric. -/
theorem orbitLineNormSq_symm_proj (i : Idx) {z : Fin (n - 1) → ℂ} (hz : z ∈ i.2.U) (a : ℂ) :
    hw.orbitLineNormSq u hgen t hh hN hcharts
      ⟨i.2.proj z, ((Z).localTriv i).symm (i.2.proj z) a⟩ =
        i.2.orbitLineMetric z ^ N * ‖a‖ ^ 2 := by
  have hq : i.2.proj z ∈ i.2.V := i.2.image_proj ▸ Set.mem_image_of_mem _ hz
  rw [hw.orbitLineNormSq_eq u hgen t hh hN hcharts i, ((Z).localTriv i).apply_mk_symm hq]
  exact congrArg (fun x ↦ x * ‖a‖ ^ 2) (i.2.orbitLinePowerMetric_proj N hz)

end LeanGeometry.Kahler.IsPositiveForm
