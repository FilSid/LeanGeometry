module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleQuotientChartData
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Holomorphic transitions between circle quotient charts

In two flow boxes related by a circle element the transition commutes with
small real time translations. Subtracting the time coordinate and applying
the identity theorem removes the complex time dependence. The transition
with the inverse circle element gives a local inverse on the transverse disk.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA Filter Set
open scoped ContDiff Manifold Topology

private theorem independent_of_time {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {P : ℂ × E → W} {a : ℂ} {z : E}
    (hp : ContDiffAt ℂ ω P (a,z))
    (he : ∀ᶠ y in 𝓝 z, ∀ᶠ r : ℝ in 𝓝 0, P ((r : ℂ) + a,y) = P (a,y)) :
    ∀ᶠ p in 𝓝 (a,z), P p = P (a,p.2) := by
  have h := hp.eventually (by simp)
  rw [nhds_prod_eq] at h ⊢
  obtain ⟨T,hT,U,hU,htu⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hT
  let D := Metric.ball a r
  have ha : a ∈ D := Metric.mem_ball_self hr
  have hreal : Tendsto (fun t : ℝ ↦ (t : ℂ) + a) (𝓝[≠] 0) (𝓝[≠] a) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun r : ℝ ↦ (r : ℂ) + a) := Complex.continuous_ofReal.add continuous_const
      simpa only [Complex.ofReal_zero, zero_add] using (hc.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact show (t : ℂ) + a ≠ a by simpa using (show t ≠ 0 from ht)
  filter_upwards [Filter.prod_mem_prod (Metric.ball_mem_nhds _ hr) (inter_mem hU he)]
    with ⟨s,y⟩ ⟨hs,hy,heq⟩
  have hP : AnalyticOnNhd ℂ (fun t ↦ P (t,y)) D := fun t ht ↦
    ((htu (show (t,y) ∈ T ×ˢ U from ⟨hb ht,hy⟩)).comp
      (f := fun b ↦ (b,y)) t (contDiffAt_id.prodMk contDiffAt_const)).analyticAt
  have hf : ∃ᶠ b in 𝓝[≠] a, P (b,y) = P (a,y) := by
    intro hne
    obtain ⟨t, ht, ht'⟩ := ((hreal.eventually hne).and
      (heq.filter_mono nhdsWithin_le_nhds)).exists
    exact ht ht'
  exact hP.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
    (convex_ball _ _).isPreconnected ha hf hs

private theorem localDiffeomorph_of_left_inverse {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {A A' : E → E} {z : E} (ha : ContDiffAt ℂ ω A z)
    (ha' : ContDiffAt ℂ ω A' (A z)) (he : ∀ᶠ y in 𝓝 z, A' (A y) = y) :
    IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω A z := by
  have he' : A' ∘ A =ᶠ[𝓝 z] id := he
  have h := he'.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp z (ha'.differentiableAt (by simp)) (ha.differentiableAt (by simp)),
    fderiv_id] at h
  have hi : Function.Injective (fderiv ℂ A z) :=
    Function.LeftInverse.injective (g := fderiv ℂ A' (A z)) fun v ↦ DFunLike.congr_fun h v
  obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp (ha.eventually (by simp))
  let _ := FiniteDimensional.completeSpace ℂ E
  exact TauCeti.isLocalDiffeomorphAt_of_fderiv_eq
    (show ContDiffOn ℂ ω A U from fun _ hy ↦ (hU hy).contDiffWithinAt)
    ho hz (by simp) (e := (LinearMap.linearEquivOfInjective
      (fderiv ℂ A z).toLinearMap hi rfl).toContinuousLinearEquiv) rfl

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x y : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t y)
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω fun y : X ↦ g • y)

local notation "E" => (Fin (n - 1) → ℂ)
local notation "M" => 𝓘(ℂ, Fin n → ℂ)
local notation "J" => 𝓘(ℂ, ℂ × E)
local notation "K" => 𝓘(ℂ, E)

include hh in
private theorem exists_transition_aux {z v : E} {g : Circle} (hz : z ∈ C.U)
    (hv : v ∈ D.U) (hg : g • C.σ z = D.σ v) :
    ∃ (A : E → E) (B : E → ℂ), A z = v ∧
      B z = D.y (t,v) • Complex.I - C.y (t,z) • Complex.I ∧
      ContDiffAt ℂ ω A z ∧ ContDiffAt ℂ ω B z ∧
      ∀ᶠ p in 𝓝 (C.y (t,z) • Complex.I,z), p ∈ C.box.source ∧
        (p.1 + B p.2,A p.2) ∈ D.box.source ∧
        g • C.F p = D.F (p.1 + B p.2,A p.2) ∧
        D.box.symm (g • C.F p) = (p.1 + B p.2,A p.2) := by
  let a := C.y (t,z) • Complex.I
  let b := D.y (t,v) • Complex.I
  have hc : (a,z) ∈ C.box.source := C.graph_mem z hz
  have hgf : g • C.F (a,z) = (D.σ v).val := by
    rw [← C.σ_eq z hz]
    exact congrArg Subtype.val hg
  have hgd : g • C.F (a,z) ∈ D.box.target := hgf.symm ▸ (D.symm_σ hv).1
  let T := fun p : ℂ × E ↦ D.box.symm (g • C.F p)
  have ht0 : T (a,z) = (b,v) := by
    rw [show T (a,z) = D.box.symm (g • C.F (a,z)) from rfl, hgf]
    exact (D.symm_σ hv).2
  have hcf : ContMDiffAt J M ω C.F (a,z) :=
    ((C.holomorphic _ hc).contMDiffAt (C.box.open_source.mem_nhds hc)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (C.box.open_source.mem_nhds hc) C.F_eq)
  have hgt : ContMDiffAt J M ω (fun p ↦ g • C.F p) (a,z) := (hh g _).comp _ hcf
  have ht : ContDiffAt ℂ ω T (a,z) := contMDiffAt_iff_contDiffAt.mp
    (((D.holomorphic_symm _ hgd).contMDiffAt (D.box.open_target.mem_nhds hgd)).comp
      (f := fun p ↦ g • C.F p) (a,z) hgt)
  have hm : ∀ᶠ p in 𝓝 (a,z), g • C.F p ∈ D.box.target :=
    hgt.continuousAt.eventually (D.box.open_target.eventually_mem hgd)
  have he (p : ℂ × E) (hp : g • C.F p ∈ D.box.target) : g • C.F p = D.F (T p) :=
    ((D.F_eq (D.box.map_target hp)).trans (D.box.right_inv hp)).symm
  let P := fun p : ℂ × E ↦ ((T p).1 - p.1, (T p).2)
  have hp : ContDiffAt ℂ ω P (a,z) := (ht.fst.sub contDiffAt_fst).prodMk ht.snd
  have hfix : ∀ᶠ p in 𝓝 (a,z), P p = P (a,p.2) := by
    apply independent_of_time hp
    have hlim : Tendsto (fun q ↦ (a,q)) (𝓝 z) (𝓝 (a,z)) := tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hlim.eventually hm] with q hq
    let r := T (a,q)
    have hr : r ∈ D.box.source := D.box.map_target hq
    have hu : Tendsto (fun s : ℝ ↦ ((s : ℂ) + r.1,r.2)) (𝓝 0) (𝓝 r) := by
      have hu' : Continuous (fun s : ℝ ↦ ((s : ℂ) + r.1,r.2)) :=
        (Complex.continuous_ofReal.add continuous_const).prodMk continuous_const
      simpa only [Complex.ofReal_zero, zero_add, Prod.mk.eta] using hu'.tendsto 0
    filter_upwards [hu.eventually (D.box.open_source.eventually_mem hr)] with s hs
    have hT : T ((s : ℂ) + a,q) = ((s : ℂ) + r.1,r.2) := by
      change D.box.symm (g • C.F ((s : ℂ) + (a,q).1,(a,q).2)) = _
      rw [C.translate s (a,q), ← mul_smul, mul_comm, mul_smul, he (a,q) hq,
        ← D.translate s r, D.F_eq hs, D.box.left_inv hs]
    change ((T ((s : ℂ) + a,q)).1 - ((s : ℂ) + a), (T ((s : ℂ) + a,q)).2) =
      (r.1 - a, r.2)
    rw [hT, add_sub_add_left_eq_sub]
  let A := fun q ↦ (T (a,q)).2
  let B := fun q ↦ (T (a,q)).1 - a
  have hu : ContDiffAt ℂ ω (fun q ↦ P (a,q)) z :=
    hp.comp (f := fun q ↦ (a,q)) z (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨A, B, congrArg Prod.snd ht0, congrArg (fun p ↦ p.1 - a) ht0, hu.snd, hu.fst, ?_⟩
  filter_upwards [C.box.open_source.eventually_mem hc, hm, hfix] with p hpc hpd hpeq
  have htp : (p.1 + B p.2,A p.2) = T p := by
    change ((T p).1 - p.1, (T p).2) = (B p.2, A p.2) at hpeq
    rw [← (Prod.mk.inj hpeq).1, ← (Prod.mk.inj hpeq).2, add_sub_cancel, Prod.mk.eta]
  rw [htp]
  exact ⟨hpc, D.box.map_target hpd, he p hpd, rfl⟩

include hh in
/-- Transition between flow boxes at two representatives of the same orbit.
The transverse component is locally biholomorphic. The time component is
translation by a holomorphic function of the transverse variable alone. -/
theorem exists_holomorphic_transition {z v : E} {g : Circle} (hz : z ∈ C.U)
    (hv : v ∈ D.U) (hg : g • C.σ z = D.σ v) :
    ∃ (A : E → E) (B : E → ℂ), A z = v ∧
      B z = D.y (t,v) • Complex.I - C.y (t,z) • Complex.I ∧
      IsLocalDiffeomorphAt K K ω A z ∧ ContDiffAt ℂ ω B z ∧
      ∀ᶠ p in 𝓝 (C.y (t,z) • Complex.I,z), p ∈ C.box.source ∧
        (p.1 + B p.2,A p.2) ∈ D.box.source ∧
        g • C.F p = D.F (p.1 + B p.2,A p.2) ∧
        D.box.symm (g • C.F p) = (p.1 + B p.2,A p.2) := by
  obtain ⟨A, B, haz, hbz, ha, hb, ht⟩ := C.exists_transition_aux D hh hz hv hg
  obtain ⟨A', B', _, _, ha', _, ht'⟩ :=
    D.exists_transition_aux C hh hv hz (show g⁻¹ • D.σ v = C.σ z by rw [← hg, inv_smul_smul])
  refine ⟨A, B, haz, hbz, localDiffeomorph_of_left_inverse ha (by rwa [haz]) ?_, hb, ht⟩
  let a := C.y (t,z) • Complex.I
  have hu : Tendsto (fun q ↦ (a,q)) (𝓝 z) (𝓝 (a,z)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  have hv' : Tendsto (fun q ↦ (a + B q,A q)) (𝓝 z) (𝓝 (D.y (t,v) • Complex.I,v)) := by
    have h : ContinuousAt (fun q ↦ (a + B q,A q)) z :=
      (continuousAt_const.add hb.continuousAt).prodMk ha.continuousAt
    simpa only [a, hbz, haz, add_sub_cancel] using h.tendsto
  filter_upwards [hu.eventually ht, hv'.eventually ht'] with q hq hq'
  have h := hq'.2.2.2
  rw [← hq.2.2.1, inv_smul_smul, C.F_eq hq.1, C.box.left_inv hq.1] at h
  exact (congrArg Prod.snd h).symm

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
