module

public import LeanGeometry.KahlerRicciFlow.MetricPerturbation
public import LeanGeometry.KahlerRicciFlow.PerturbedPotential
public import LeanGeometry.KahlerRicciFlow.HeatChart
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# From linear heat solvability to an exact nonlinear equation on a short interval

Tosatti §3.3, (3.8)–(3.10). The variations are actual C² spatial potentials
with a time derivative. The Banach realization and linear existence are
hypotheses. The kernel, bounded inverse, derivative, positive neighborhood
and delayed nonlinear solution are conclusions.
-/

public section
namespace KAWA
open Set Filter Matrix LeanGeometry
open scoped Topology Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise

local notation "J" => Icc (0 : ℝ) 1
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
variable {s : Finset X} {K : X → Set (Fin n → ℂ)} {α : ℝ} {e : X → Chart n X}
  {S : ℝ} {w : ℝ → ↥(closedForms n X)}
local notation "P" => ChartPoints s K
local notation "G" => (chartForcing s e K α)
local notation "π" => (chartPoint (s := s) (K := K) e)
local notation "slice(" f "," t ")" => (fun y ↦ f (y,t))

private theorem chart_heat_zero (hp : ∀ t ∈ J, IsKahler (w t))
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (f : X × ℝ → ℝ) (hf : ContinuousOn f (univ ×ˢ J)) (h₀ : ∀ x, f (x,0) = 0)
    (hs : ∀ t ∈ J, ∀ i : Chart n X, ∀ z ∈ i.val.target,
      ContDiffAt ℝ 2 (slice(f,t) ∘ i.val.symm) z)
    (T : G)
    (ht : ∀ x, ∀ t : ↥J, 0 < t.val → HasDerivWithinAt (fun r ↦ f (x,r))
      (T.val.1 (x,t)) (Iio t.val) t.val)
    (he : ∀ p : P, T.val.1 (π p) =
      ((metricMatrix (w p.2.val.1) (e p.1) p.2.val.2)⁻¹ * chartLevi slice(f,p.2.val.1) (e p.1) p.2.val.2).trace.re) :
    ∀ x, ∀ t ∈ J, f (x,t) = 0 := by
  let c : X → Chart n X := fun x ↦ ⟨chartAt V x, chart_mem_atlas _ x⟩
  let a := fun p : X × ℝ ↦ metricMatrix (w p.2) (c p.1) ((c p.1).val p.1)
  have hz (x : X) : (c x).val x ∈ (c x).val.target :=
    (c x).val.map_source (mem_chart_source _ _)
  have hp' : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, (a (x,t)).PosDef :=
    fun t h x ↦ metricMatrix_posDef (hp t (Ioc_subset_Icc_self h)) (c x) (hz x)
  have hs' : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, ContDiffAt ℝ 2
      (slice(f,t) ∘ (chartAt V x).symm) (chartAt V x x) :=
    fun t h x ↦ hs t (Ioc_subset_Icc_self h) (c x) _ (hz x)
  intro x t h
  apply abs_nonpos_iff.mp
  rw [show (0 : ℝ) = 0 + 0 * t by simp]
  refine linear_heat_abs_le (h := fun _ ↦ 0) hf (fun y ↦ by simp [h₀])
    (fun _ _ _ ↦ by simp) hp' hs' ?_ x h
  intro r hr y
  obtain ⟨i,hi,hy,hy'⟩ := hc y
  have hr' := Ioc_subset_Icc_self hr
  let p : P := ⟨⟨i,hi⟩,⟨(r,(e i).val y),hr',interior_subset hy'⟩⟩
  have hπ : π p = (y,⟨r,hr'⟩) := Prod.ext ((e i).val.left_inv hy) rfl
  have hl : (c y).val.symm ((c y).val y) = y := (c y).val.left_inv (mem_chart_source _ _)
  have hh := trace_chartLevi_change (u := slice(f,r)) (hp r hr') (c y) (e i) (hz y)
    (hl.symm ▸ hy) (hs r hr' (e i) _ ((e i).val.map_source (by rw [hl]; exact hy)))
  rw [hl] at hh
  have hd := ht y ⟨r,hr'⟩ hr.1
  rw [← hπ,he] at hd
  rw [add_zero]
  change HasDerivWithinAt _ (((metricMatrix (w r) (c y) ((c y).val y))⁻¹ *
    chartLevi slice(f,r) (c y) ((c y).val y)).trace.re) _ _
  rw [hh]
  exact hd

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

omit [T2Space X] [CompactSpace X] [CompleteSpace E] in
private theorem levi_lift_change (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (f : E → X × ℝ → ℝ) (hs : ∀ u, ∀ t ∈ J, ∀ i : Chart n X, ∀ z ∈ i.val.target,
      ContDiffAt ℝ 2 (slice((f u),t) ∘ i.val.symm) z)
    (B : P → E →L[ℝ] M)
    (hB : ∀ p u, B p u = chartLevi slice((f u),p.2.val.1) (e p.1) p.2.val.2)
    (p q : P) (he : π p = π q) :
    let D := LinearMap.toMatrix' (fderiv ℂ ((e q.1).val ∘ (e p.1).val.symm) p.2.val.2).toLinearMap
    ∀ u, B p u = Dᴴ * B q u * D := by
  intro D u
  have hx : (e p.1).val.symm p.2.val.2 = (e q.1).val.symm q.2.val.2 :=
    congrArg Prod.fst he
  have ht : p.2.val.1 = q.2.val.1 := congrArg (fun x ↦ x.2.val) he
  have hz := (hK q.1).2 q.2.property.2
  have hq := (e q.1).val.map_target hz
  have hm := chartLevi_change (u := slice((f u),p.2.val.1)) (e p.1) (e q.1)
    ((hK p.1).2 p.2.property.2) (hx.symm ▸ hq)
    (hs u _ p.2.property.1 _ _ (by rw [hx,(e q.1).val.right_inv hz]; exact hz))
  dsimp only at hm
  rw [hx,(e q.1).val.right_inv hz] at hm
  rw [hB,hB,← ht]
  exact hm

/-- With linear existence for all forcing and trace data, the true Levi
variation solves the nonlinear equation on a common positive interval.
The fixed Banach spaces still have to be realized by parabolic potentials
and initial traces. This is a reduction, prior to regularity improvement. -/
theorem SmoothMetricFamily.perturb_heat (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) (hl : α < 1)
    {H : X × ℝ → ℝ} (hH : SmoothScalarFamily (n := n) H S) (h0 : ∀ x, H (x,0) = 0)
    (f : E → X × ℝ → ℝ) (hf : ∀ u, ContinuousOn (f u) (univ ×ˢ J))
    (hz : ∀ u, (∀ x, ∀ t ∈ J, f u (x,t) = 0) → u = 0)
    (hs : ∀ u, ∀ t ∈ J, ∀ i : Chart n X, ∀ z ∈ i.val.target,
      ContDiffAt ℝ 2 (slice((f u),t) ∘ i.val.symm) z)
    (T : E →L[ℝ] G)
    (ht : ∀ u x, ∀ t : ↥J, 0 < t.val → HasDerivWithinAt (fun r ↦ f u (x,r))
      ((T u).val.1 (x,t)) (Iio t.val) t.val)
    (I : E →L[ℝ] Z) (hi : ∀ u, I u = 0 ↔ ∀ x, f u (x,0) = 0)
    (B : P → E →L[ℝ] M)
    (hB : ∀ p u, B p u = chartLevi slice((f u),p.2.val.1) (e p.1) p.2.val.2)
    (hb : ∀ i j, ∃ L R : E →L[ℝ] ↥(chartPieces s K α), ∀ u p,
      (L u).val.1 p = (B p u i j).re ∧ (R u).val.1 p = (B p u i j).im)
    (hon : ∀ g : G, ∀ z : Z, ∃ u, I u = z ∧ ∀ p : P, (T u).val.1 (π p) -
      ((metricMatrix (w p.2.val.1) (e p.1) p.2.val.2)⁻¹ * B p u).trace.re = g.val.1 (π p)) :
    let A := fun p : P ↦ metricMatrix (w p.2.val.1) (e p.1) p.2.val.2
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ u : E, (∀ x, f u (x,0) = 0) ∧
      ∀ p : P, (A p + B p u).PosDef ∧
        (H ((π p).1,p.2.val.1) + ((T u).val.1 (π p) -
          Real.log ((A p + B p u).det.re / (A p).det.re)) =
            rightTimeShift ε (fun r ↦ H ((π p).1,r)) p.2.val.1) ∧
        (p.2.val.1 ≤ ε →
        H ((π p).1,p.2.val.1) + (T u).val.1 (π p) =
          Real.log ((A p + B p u).det.re / (A p).det.re)) := by
  intro A
  obtain ⟨R,hR,_⟩ := hH.exists_chartForcing_shift hc hS h0 hK hα hl
  obtain ⟨F,D,hF,hd,hD,he⟩ := hw.exists_strict_residual hS hp hK hc hα hl B hb
    (levi_lift_change hK f hs B hB) R T I
  have hinj : D.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    change D u = 0 at hu
    have hi' := (hD u).1
    rw [hu] at hi'
    apply hz
    apply chart_heat_zero hp hc (f u) (hf u) ((hi u).mp hi'.symm) (hs u) (T u) (ht u)
    intro p
    have hd' := (hD u).2 p
    rw [hu,hB] at hd'
    exact sub_eq_zero.mp hd'.symm
  have hon' : D.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨g,z⟩
    obtain ⟨u,hu,heq⟩ := hon g z
    refine ⟨u,Prod.ext ?_ ((hD u).1.trans hu)⟩
    apply holderGraph.ext
    rintro ⟨x,t⟩
    obtain ⟨i,hi',hx,hx'⟩ := hc x
    let p : P := ⟨⟨i,hi'⟩,⟨(t,(e i).val x),t.property,interior_subset hx'⟩⟩
    have hπ : π p = (x,t) := Prod.ext ((e i).val.left_inv hx) rfl
    rw [← hπ]
    exact ((hD u).2 p).trans (heq p)
  let L := ContinuousLinearEquiv.ofBijective D hinj hon'
  have hd' : HasStrictFDerivAt F (L : E →L[ℝ] _) 0 := by
    rwa [ContinuousLinearEquiv.coe_ofBijective]
  have hpos := hw.eventually_posDef_add hS hp hK B hb (by
    intro p u
    rw [hB]
    exact isHermitian_leviMatrix (hs u _ p.2.property.1 _ _ ((hK p.1).2 p.2.property.2)))
  have hh := perturb_chartForcing hH hS h0 hc hK hα hl (F := F) (a := 0)
    (by rw [hF]; exact hR) (by rw [hF]) hd' (he.and hpos)
  filter_upwards [hh] with ε hε
  obtain ⟨u,⟨⟨hI,hu⟩,hP⟩,hZ,hshift,hU⟩ := hε
  refine ⟨u,(hi u).mp (hI.symm.trans hZ),fun p ↦ ⟨hP p,?_,fun h ↦ ?_⟩⟩
  · have hn := (hu p).2.symm.trans (hshift (π p))
    rw [hR] at hn
    exact hn
  have hn := (hu p).2.symm.trans (hU (π p) h)
  rw [hR,← add_sub_assoc] at hn
  exact sub_eq_zero.mp hn

end KAWA
