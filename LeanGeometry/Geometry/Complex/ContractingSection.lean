module

public import LeanGeometry.Geometry.Complex.ClosedForms
public import Mathlib.Dynamics.Flow
public import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-! # Extending a local section by a contracting flow

On an invariant set attracted to one point in backward time, homogeneous
coordinates are bijective as soon as they admit a local inverse there.
To extend holomorphicity, fix one contraction time for a neighborhood of
each point, use the chart at the attracting point, and flow back.
-/

public section
namespace KAWA
open Filter Set
open scoped Topology ContDiff

variable {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E]

private theorem tendsto_dilation_atBot [NormedSpace ℝ E] (z : E) :
    Tendsto (fun t ↦ Real.exp t • z) atBot (𝓝 0) := by
  simpa only [zero_smul] using Real.tendsto_exp_atBot.smul_const z

/-- A local inverse for homogeneous coordinates on an invariant set extends
to a bijection if every orbit there converges backward to the same point.
No regularity of the coordinates or their inverse is needed. -/
theorem bijOn_of_contracting_flow [NormedSpace ℝ E] (Ψ : Flow ℝ X) (Z : X → E)
    (A : Set X) (x : X) (hlim : ∀ y ∈ A, Tendsto (fun t ↦ Ψ t y) atBot (𝓝 x))
    (hA : ∀ t, MapsTo (Ψ t) A A) (hZ : ∀ t y, Z (Ψ t y) = Real.exp t • Z y)
    (L : E → X) (hr : ∀ᶠ z in 𝓝 0, Z (L z) = z ∧ L z ∈ A)
    (hl : ∀ᶠ y in 𝓝 x, y ∈ A → L (Z y) = y) : BijOn Z A univ := by
  refine ⟨mapsTo_univ _ _, ?_, ?_⟩
  · intro y hy w hw hyw
    obtain ⟨t, h₁, h₂⟩ := (((hlim y hy).eventually hl).and ((hlim w hw).eventually hl)).exists
    have he : Ψ t y = Ψ t w := by
      rw [← h₁ (hA t hy), ← h₂ (hA t hw), hZ, hZ, hyw]
    apply_fun Ψ (-t) at he
    rwa [← Ψ.map_add, ← Ψ.map_add, neg_add_cancel, Ψ.map_zero_apply, Ψ.map_zero_apply] at he
  · intro z _
    obtain ⟨t, he, ha⟩ := ((tendsto_dilation_atBot z).eventually hr).exists
    refine ⟨Ψ (-t) (L (Real.exp t • z)), hA (-t) ha, ?_⟩
    rw [hZ, he, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

variable {n : ℕ} [ChartedSpace (Fin n → ℂ) X] [NormedSpace ℂ E]

private theorem section_regular_of_equivariant (Ψ : Flow ℝ X)
    (hΨ : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Ψ t (e.val.symm z) ∈ q.val.source → DifferentiableAt ℂ (q.val ∘ Ψ t ∘ e.val.symm) z)
    (S : E → X) (heq : ∀ t z, Ψ t (S z) = S (Real.exp t • z))
    (hc : ContinuousAt S 0)
    (hh : ∀ e : Chart n X, S 0 ∈ e.val.source → ContDiffAt ℂ ω (e.val ∘ S) 0) (z : E) :
    ContinuousAt S z ∧
      ∀ q : Chart n X, S z ∈ q.val.source → ContDiffAt ℂ ω (q.val ∘ S) z := by
  let e : Chart n X := achart (Fin n → ℂ) (S 0)
  have he : S 0 ∈ e.val.source := mem_chart_source _ _
  have hnear : ∀ᶠ y in 𝓝 0, S y ∈ e.val.source :=
    hc.eventually (e.val.open_source.eventually_mem he)
  obtain ⟨t, ht, hu⟩ := ((tendsto_dilation_atBot z).eventually
    (((hh e he).eventually (by simp)).and (eventually_eventually_nhds.mpr hnear))).exists
  let D := fun y : E ↦ Real.exp t • y
  have hD : ContDiffAt ℂ ω D z := contDiffAt_id.const_smul _
  let F := (e.val ∘ S) ∘ D
  have hF : ContDiffAt ℂ ω F z := ht.comp z hD
  have hmem : F z ∈ e.val.target := e.val.map_source hu.self_of_nhds
  have hlocal : S =ᶠ[𝓝 z] (Ψ (-t) ∘ e.val.symm) ∘ F := by
    filter_upwards [hD.continuousAt.eventually hu] with y hy
    change S y = Ψ (-t) (e.val.symm (e.val (S (D y))))
    rw [e.val.left_inv hy, ← heq, ← Ψ.map_add, neg_add_cancel, Ψ.map_zero_apply]
  have hcont : ContinuousAt (Ψ (-t) ∘ e.val.symm) (F z) :=
    (Ψ.continuous_toFun _).continuousAt.comp (e.val.continuousAt_symm hmem)
  refine ⟨(hcont.comp hF.continuousAt).congr_of_eventuallyEq hlocal, ?_⟩
  intro q hq
  rw [hlocal.eq_of_nhds] at hq
  let U := {u | u ∈ e.val.target ∧ Ψ (-t) (e.val.symm u) ∈ q.val.source}
  have hU : U ∈ 𝓝 (F z) := (e.val.open_target.eventually_mem hmem).and
    (hcont.eventually (q.val.open_source.eventually_mem hq))
  have hd : DifferentiableOn ℂ (q.val ∘ Ψ (-t) ∘ e.val.symm) U :=
    fun u hu ↦ (hΨ _ e q u hu.1 hu.2).differentiableWithinAt
  have ha : ContDiffAt ℂ ω (q.val ∘ Ψ (-t) ∘ e.val.symm) (F z) :=
    (hd.analyticAt_of_finiteDimensional hU).contDiffAt
  exact (ha.comp z hF).congr_of_eventuallyEq (hlocal.fun_comp q.val)

/-- On a fiber of the backward limit map, a local holomorphic inverse for
homogeneous coordinates extends to an equivariant holomorphic section.
The section parametrizes precisely the whole fiber, including its center. -/
theorem exists_holomorphic_section_of_contracting_flow (Ψ : Flow ℝ X) (Z : X → E) (R : X → X)
    (x : X) (hΨ : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Ψ t (e.val.symm z) ∈ q.val.source → DifferentiableAt ℂ (q.val ∘ Ψ t ∘ e.val.symm) z)
    (hlim : ∀ y, Tendsto (fun t ↦ Ψ t y) atBot (𝓝 (R y)))
    (hR : ∀ t y, R (Ψ t y) = R y) (hZ : ∀ t y, Z (Ψ t y) = Real.exp t • Z y)
    (hloc : ∃ (U : Set X) (L : E → X), IsOpen U ∧ x ∈ U ∧ L 0 = x ∧ ContinuousAt L 0 ∧
      (∀ e : Chart n X, x ∈ e.val.source → ContDiffAt ℂ ω (e.val ∘ L) 0) ∧
      (∀ᶠ z in 𝓝 0, Z (L z) = z ∧ R (L z) = x) ∧ ∀ y ∈ U, R y = x → L (Z y) = y) :
    ∃ S : E → X, Continuous S ∧ (∀ z, Z (S z) = z) ∧ (∀ y, R y = x ↔ S (Z y) = y) ∧
      (∀ (e : Chart n X) z, S z ∈ e.val.source → ContDiffAt ℂ ω (e.val ∘ S) z) ∧
      ∀ t z, Ψ t (S z) = S (Real.exp t • z) := by
  obtain ⟨U, L, ho, hx, h₀, hc, hh, hr, hl⟩ := hloc
  let A := {y | R y = x}
  have hb : BijOn Z A univ := by
    apply bijOn_of_contracting_flow Ψ Z A x _ _ hZ L hr
    · exact (ho.eventually_mem hx).mono hl
    · intro y hy
      rw [← (show R y = x from hy)]
      exact hlim y
    · exact fun t y hy ↦ (hR t y).trans hy
  let _ : Nonempty X := ⟨x⟩
  let S := Function.invFunOn Z A
  have hz (z : E) : Z (S z) = z := hb.invOn_invFunOn.2 (mem_univ z)
  have hs (z : E) : R (S z) = x := hb.surjOn.mapsTo_invFunOn (mem_univ z)
  have hi (y : X) : R y = x ↔ S (Z y) = y :=
    ⟨fun hy ↦ hb.invOn_invFunOn.1 hy, fun hy ↦ hy ▸ hs (Z y)⟩
  have heq (t : ℝ) (z : E) : Ψ t (S z) = S (Real.exp t • z) := by
    have h := (hi (Ψ t (S z))).mp ((hR t _).trans (hs z))
    rwa [hZ, hz, eq_comm] at h
  have he : S =ᶠ[𝓝 0] L := by
    filter_upwards [hr] with z hz'
    simpa only [hz'.1] using (hi (L z)).mp hz'.2
  have hhol (e : Chart n X) (he' : S 0 ∈ e.val.source) : ContDiffAt ℂ ω (e.val ∘ S) 0 := by
    rw [he.eq_of_nhds, h₀] at he'
    exact (hh e he').congr_of_eventuallyEq (he.fun_comp e.val)
  have hreg := section_regular_of_equivariant Ψ hΨ S heq (hc.congr he.symm) hhol
  exact ⟨S, continuous_iff_continuousAt.mpr fun z ↦ (hreg z).1, hz, hi,
    fun e z ↦ (hreg z).2 e, heq⟩

end KAWA
