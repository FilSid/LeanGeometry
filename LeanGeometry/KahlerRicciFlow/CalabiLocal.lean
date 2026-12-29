module

public import LeanGeometry.KahlerRicciFlow.CalabiDerivative
import all LeanGeometry.KahlerRicciFlow.TraceBarrier
import LeanGeometry.Analysis.PDE.ParabolicComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A local maximum principle for the Calabi energy

In Sherman–Weinkove §2, take u = ψ² S. This proves the implication from a
localized heat inequality of the form (2.6) to a bound as in (2.9), using
the trace dissipation for the actual flow. The bounded time weight t/(1+t)
avoids a constant depending on the terminal time. The localized evolution
inequality itself, including errors from the cutoff, remains a separate step.
-/

public section
namespace KAWA
open Set Filter
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [T2Space X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

private theorem trace_time_diff (hb : IsKahler b)
    {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T s : ℝ}
    (hw : IsKahlerRicciFlow w₀ w T) (hs : s ∈ Ico 0 T) (y : X) :
    DifferentiableWithinAt ℝ (fun t ↦ metricTrace hb (w t) y) (Ico 0 T) s := by
  let e : Chart n X := ⟨chartAt V y, chart_mem_atlas _ _⟩
  have hy : y ∈ e.val.source := mem_chart_source _ _
  have hd := hw.hasDerivWithinAt_metricMatrix hs (hw.2.2.choose s hs) e (e.val.map_source hy)
  let L := Complex.reCLM.comp (Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap
  let A := (LinearMap.mulLeft ℝ (metricMatrix b e (e.val y))⁻¹).toContinuousLinearMap
  simp only [trace_on_chart hb _ e y hy]
  exact ((L.comp A).hasFDerivAt.comp_hasDerivWithinAt s hd).differentiableWithinAt

private theorem absorb {f d u v p q r S A B L : ℝ}
    (hf : f ∈ Icc (0 : ℝ) 1) (hd : d ≤ 1) (hu : u ∈ Icc (0 : ℝ) S)
    (hA : 0 ≤ A) (hL : 0 < L)
    (hh : d * u + f * v + (A + 2) * L * p ≥ f * q + (A + 2) * L * r)
    (hv : v - q ≤ A * (1 + S)) (hp : p - r + S / L ≤ B) :
    f * u ≤ A + (A + 2) * L * B := by
  have hd' := (mul_le_of_le_one_left hu.1 hd).trans hu.2
  have hf' := (mul_le_of_le_one_left hu.1 hf.2).trans hu.2
  have hv' := (mul_le_mul_of_nonneg_left hv hf.1).trans
    (mul_le_of_le_one_left (mul_nonneg hA (add_nonneg zero_le_one (hu.1.trans hu.2))) hf.2)
  have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ (A + 2) * L by positivity)
  rw [mul_add, mul_assoc (A+2) L (S/L), mul_div_cancel₀ _ hL.ne'] at hp'
  linarith only [hh, hd', hf', hv', hp']

/-- A nonnegative localization of the Calabi energy vanishing off the interior
of K has two bounds. The first is independent of initial data. The second
propagates a bound at zero with no loss in time. The heat hypothesis is on
the localization, with the unlocalized energy on the right hand side. -/
theorem calabi_cutoff_bound (hb : IsKahler b) {K : Set X} (hK : IsCompact K)
    {N A : ℝ} (hN : 0 < N) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w₀ : ↥(closedForms n X)) (T : ℝ)
      (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
      (∀ t ∈ Ico 0 T, ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ K →
        ∀ v : V, N⁻¹ * b.val e z ![v, Complex.I • v] ≤ (w t).val e z ![v, Complex.I • v] ∧
          (w t).val e z ![v, Complex.I • v] ≤ N * b.val e z ![v, Complex.I • v]) →
      ∀ u : ℝ → FunR, ContinuousOn (fun p : X × ℝ ↦ u p.2 p.1) (K ×ˢ Ico 0 T) →
      (∀ t (ht : t ∈ Ico 0 T), ∀ x ∈ K,
        u t x ∈ Icc 0 (calabiFunction hb (hw.2.2.choose t ht) x)) →
      (∀ t ∈ Ico 0 T, ∀ x ∈ K, x ∉ interior K → u t x = 0) →
      (∀ t (ht : t ∈ Ioo 0 T), ∀ x ∈ interior K,
        let hg := hw.2.2.choose t ⟨ht.1.le,ht.2⟩
        DifferentiableAt ℝ (fun s ↦ u s x) t ∧
        deriv (fun s ↦ u s x) t - complexLaplacian hg (u t) x ≤
          A * (1 + calabiFunction hb hg x)) →
      (∀ t ∈ Ico 0 T, ∀ x ∈ K, t / (1 + t) * u t x ≤ C) ∧
      (∀ M : ℝ, 0 ≤ M → (∀ x ∈ K, u 0 x ≤ M) →
        ∀ t ∈ Ico 0 T, ∀ x ∈ K, u t x ≤ M + C) := by
  obtain ⟨B,hB,htrace⟩ := trace_heat_calabiFunction_on hb hN
  let L := N * n + 1
  have hL : 0 < L := by unfold L; positivity
  let D := (A + 2) * L
  have hD : 0 < D := by unfold D; positivity
  let P := A + D * B
  have hP : 0 ≤ P := by unfold P; positivity
  let C := P + D * (N * n)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro w₀ T w hw hc u hcont hu hfront hheat
  have hmain (f : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
      (hf : ContinuousOn f (Ico 0 T)) (hf' : ∀ t ∈ Ico 0 T, f t ∈ Icc (0 : ℝ) 1)
      (hd : ∀ t ∈ Ioo 0 T, ∃ d ≤ (1 : ℝ), HasDerivAt f d t)
      (hi : ∀ x ∈ K, f 0 * u 0 x ≤ M) :
      ∀ t ∈ Ico 0 T, ∀ x ∈ K, f t * u t x ≤ M + C := by
    intro t ht x hx
    let Q : X × ℝ → ℝ := fun p ↦ f p.2 * u p.2 p.1 + D * metricTrace hb (w p.2) p.1
    have ht' : t ∈ Icc (0 : ℝ) t := ⟨ht.1,le_rfl⟩
    have hs : Icc 0 t ⊆ Ico 0 T := fun _ hr ↦ ⟨hr.1,hr.2.trans_lt ht.2⟩
    have hq : ContinuousOn Q (K ×ˢ Ico 0 T) :=
      ((hf.comp (s := K ×ˢ Ico 0 T) continuousOn_snd (fun _ h ↦ h.2)).mul hcont).add
        (continuousOn_const.mul ((hw.1.continuousOn_metricTrace hb).mono
          (prod_mono_left (subset_univ K))))
    obtain ⟨⟨y,s⟩,hy,hm⟩ := (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := t))).exists_isMaxOn
      ⟨(x,t),hx,ht'⟩ (hq.mono (prod_mono_right hs))
    have hy' : y ∈ K := hy.1
    have hst : s ∈ Icc (0 : ℝ) t := hy.2
    have hst' := hs hst
    have hg := hw.2.2.choose s hst'
    have htx := metricTrace_nonneg hb (hw.2.2.choose t ht) x
    have hxt : f t * u t x ≤ Q (x,t) :=
      le_add_of_nonneg_right (mul_nonneg hD.le htx)
    apply (hxt.trans (hm (show (x,t) ∈ K ×ˢ Icc 0 t from ⟨hx,ht'⟩))).trans
    have htr : metricTrace hb (w s) y ≤ N * n := by
      let e : Chart n X := ⟨chartAt V y, chart_mem_atlas _ _⟩
      have he : y ∈ e.val.source := mem_chart_source _ _
      have hz := e.val.map_source he
      have hky : e.val.symm (e.val y) ∈ K := by rwa [e.val.left_inv he]
      simpa only [e.val.left_inv he] using
        (metricTrace_le_of_form_le hb e hz (g := w s) (N := N)
          (fun v ↦ (hc s hst' e _ hz hky v).2))
    suffices hfu : f s * u s y ≤ M + P by
      change f s * u s y + D * metricTrace hb (w s) y ≤ M + (P + D * (N * n))
      rw [← add_assoc]
      exact add_le_add hfu (mul_le_mul_of_nonneg_left htr hD.le)
    rcases hst.1.eq_or_lt with h0|hpos
    · subst s
      exact (hi y hy').trans (le_add_of_nonneg_right hP)
    by_cases hiy : y ∈ interior K
    · have hop : s ∈ Ioo (0 : ℝ) T := ⟨hpos,hst'.2⟩
      have hmax : IsLocalMax (⇑(f s • u s + D • metricTrace hb (w s))) y := by
        filter_upwards [mem_interior_iff_mem_nhds.mp hiy] with z hz
        exact hm (show (z,s) ∈ K ×ˢ Icc 0 t from ⟨hz,hst⟩)
      have hlap := (complexLaplacian_maximum hg _ hmax).2
      rw [map_add, map_smul, map_smul] at hlap
      change f s * complexLaplacian hg (u s) y +
        D * complexLaplacian hg (metricTrace hb (w s)) y ≤ 0 at hlap
      obtain ⟨d,hd',hdf⟩ := hd s hop
      obtain ⟨hdiff,huheat⟩ := hheat s hop y hiy
      have hdt := (trace_time_diff hb hw hst' y).hasDerivWithinAt
      have hdt' := hdt.hasDerivAt (Ico_mem_nhds hpos hst'.2)
      have hder := ((hdf.fun_mul hdiff.hasDerivAt).fun_add (hdt'.const_mul D)).hasDerivWithinAt (s := Iio s)
      have hp := left_deriv_nonneg_at_max hpos hder (fun r hr ↦
        hm (show (y,r) ∈ K ×ˢ Icc 0 t from ⟨hy',hr.1,hr.2.trans hst.2⟩))
      have htHeat := htrace K w₀ T w hw hc s hst' y hy'
      exact (absorb (hf' s hst') hd' (hu s hst' y hy') hA hL
        (hlap.trans hp) huheat htHeat).trans (le_add_of_nonneg_left hM)
    · rw [hfront s hst' y hy' hiy, mul_zero]
      exact add_nonneg hM hP
  constructor
  · have hp (t : ℝ) (ht : t ∈ Ico (0 : ℝ) T) : 0 < 1 + t := add_pos_of_pos_of_nonneg one_pos ht.1
    have ht : ContinuousOn (fun t : ℝ ↦ t / (1 + t)) (Ico 0 T) :=
      continuousOn_id.div (continuousOn_const.add continuousOn_id) (fun t h ↦ (hp t h).ne')
    have hf (t : ℝ) (h : t ∈ Ico (0 : ℝ) T) : t / (1+t) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg h.1 (hp t h).le,(div_le_iff₀ (hp t h)).mpr (by simp)⟩
    have hd (t : ℝ) (h : t ∈ Ioo (0 : ℝ) T) :
        ∃ d ≤ (1 : ℝ), HasDerivAt (fun s ↦ s / (1 + s)) d t := by
      have h' := hp t ⟨h.1.le,h.2⟩
      refine ⟨_, ?_, (hasDerivAt_id' t).fun_div ((hasDerivAt_id' t).const_add 1) h'.ne'⟩
      rw [div_le_iff₀ (sq_pos_of_pos h')]
      nlinarith [h.1]
    simpa only [zero_add] using hmain _ 0 le_rfl ht hf hd (by simp)
  · intro M hM hi
    simpa only [one_mul] using hmain (fun _ ↦ 1) M hM continuousOn_const
      (fun _ _ ↦ ⟨zero_le_one,le_rfl⟩)
      (fun t _ ↦ ⟨0,zero_le_one,hasDerivAt_const t 1⟩) (by simpa using hi)

/-- For a global solution, the localized Calabi heat inequality implies both
first-order chart estimates of KAWA Theorem 3.11. Only the metric on K is
compared. On the smaller coordinate set L the localization must coincide with
the Calabi energy. The constant after ε precedes the choice of initial data. -/
theorem chart_derivative_bound_of_calabi_cutoff_heat (hb : IsKahler b)
    {K : Set X} (hK : IsCompact K) (e : Chart n X) {L : Set V} (hL : IsCompact L)
    (hs : L ⊆ e.val.target) (hin : ∀ z ∈ L, e.val.symm z ∈ K)
    {N A : ℝ} (hN : 0 < N) (hA : 0 ≤ A) :
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ, ∀ (T : ℝ)
      (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
      (∀ t ∈ Ico 0 T, ∀ (f : Chart n X) z, z ∈ f.val.target → f.val.symm z ∈ K →
        ∀ v : V, N⁻¹ * b.val f z ![v, Complex.I • v] ≤ (w t).val f z ![v, Complex.I • v] ∧
          (w t).val f z ![v, Complex.I • v] ≤ N * b.val f z ![v, Complex.I • v]) →
      ∀ u : ℝ → FunR, ContinuousOn (fun p : X × ℝ ↦ u p.2 p.1) (K ×ˢ Ico 0 T) →
      (∀ t (ht : t ∈ Ico 0 T), ∀ x ∈ K,
        u t x ∈ Icc 0 (calabiFunction hb (hw.2.2.choose t ht) x)) →
      (∀ t ∈ Ico 0 T, ∀ x ∈ K, x ∉ interior K → u t x = 0) →
      (∀ t ∈ Ico 0 T, ∀ z ∈ L, u t (e.val.symm z) = calabiEnergy b (w t) e z) →
      (∀ t (ht : t ∈ Ioo 0 T), ∀ x ∈ interior K,
        let hg := hw.2.2.choose t ⟨ht.1.le,ht.2⟩
        DifferentiableAt ℝ (fun s ↦ u s x) t ∧
        deriv (fun s ↦ u s x) t - complexLaplacian hg (u t) x ≤
          A * (1 + calabiFunction hb hg x)) →
      ∀ t ∈ Ico 0 T, ∀ z ∈ L,
        ‖iteratedFDeriv ℝ 1 ((w t).val e) z‖ ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t → ‖iteratedFDeriv ℝ 1 ((w t).val e) z‖ ≤ C ε) := by
  obtain ⟨B,_,H⟩ := calabi_cutoff_bound hb hK hN hA
  choose C hC using fun ε : ℝ ↦
    exists_chart_derivative_bound_of_calabiEnergy hb e hL hs hN (B / (ε / (1 + ε)))
  refine ⟨C, ?_⟩
  intro w₀ h₀
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn
    (calabiFunction hb h₀).contMDiff.continuous.continuousOn
  obtain ⟨C₀,hC₀⟩ := exists_chart_derivative_bound_of_calabiEnergy hb e hL hs hN (|M| + B)
  refine ⟨C₀, ?_⟩
  intro T w hw hc u hcont hu hfront hinner hheat t ht z hz
  obtain ⟨hpos,hall⟩ := H w₀ T w hw hc u hcont hu hfront hheat
  have hzero : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl,ht.1.trans_lt ht.2⟩
  have hi : ∀ x ∈ K, u 0 x ≤ |M| := by
    intro x hx
    have he : calabiFunction hb (hw.2.2.choose 0 hzero) x = calabiFunction hb h₀ x := by
      let f : Chart n X := ⟨chartAt V x, chart_mem_atlas _ _⟩
      change calabiEnergy b (w 0) f (f.val x) = calabiEnergy b w₀ f (f.val x)
      rw [hw.2.1]
    exact (hu 0 hzero x hx).2.trans (he.trans_le
      ((le_abs_self _).trans ((hM x hx).trans (le_abs_self M))))
  have hg := hw.2.2.choose t ht
  have hupper := fun v ↦ (hc t ht e z (hs hz) (hin z hz) v).2
  refine ⟨hC₀ _ hg z hz hupper ?_, fun ε hε he ↦ hC ε _ hg z hz hupper ?_⟩
  · rw [← hinner t ht z hz]
    exact hall _ (abs_nonneg M) hi t ht _ (hin z hz)
  · have hε' := div_pos hε (show (0 : ℝ) < 1 + ε by positivity)
    rw [← hinner t ht z hz, le_div_iff₀ hε', mul_comm]
    have hmono : ε / (1 + ε) ≤ t / (1 + t) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith only [he,hε])]
      linarith only [he]
    exact (mul_le_mul_of_nonneg_right hmono (hu t ht _ (hin z hz)).1).trans
      (hpos t ht _ (hin z hz))

end KAWA
