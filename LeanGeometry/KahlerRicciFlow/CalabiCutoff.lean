module

public import LeanGeometry.KahlerRicciFlow.CalabiLocal
import LeanGeometry.KahlerRicciFlow.ParabolicSymbol
import LeanGeometry.KahlerRicciFlow.FlowJets
import all LeanGeometry.KahlerRicciFlow.InitialJets
import all LeanGeometry.KahlerRicciFlow.CurvatureContinuity
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spatial cutoffs for the Calabi energy

Sherman–Weinkove §2, equations (2.3)–(2.6). Completing a square at
the level of real covectors controls the mixed derivative term. We use
1 + S in the denominator so that the estimate also holds at zeros of S.
-/

public section
namespace KAWA
open Set Matrix Filter
open scoped Manifold ContDiff Topology ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Cov" => (V →L[ℝ] ℝ)
local notation "Bilin" => (V →L[ℝ] Cov)

private noncomputable def contract (G : Mat) : Bilin →ₗ[ℝ] ℝ where
  toFun H := (G⁻¹ * leviMatrix H).trace.re
  map_add' H J := by
    have he : leviMatrix (H + J) = leviMatrix H + leviMatrix J := by
      ext i j; apply Complex.ext <;> simp [leviMatrix, leviValue] <;> ring
    rw [he,Matrix.mul_add,trace_add,Complex.add_re]
  map_smul' r H := by
    have he : leviMatrix (r • H) = r • leviMatrix H := by
      ext i j; apply Complex.ext <;> simp [leviMatrix, leviValue] <;> ring
    rw [he,Matrix.mul_smul,trace_smul,Complex.smul_re]
    rfl

private theorem contract_nonneg {G : Mat} (hG : G.PosDef) (D : Cov) :
    0 ≤ contract G (D.smulRight D) := by
  change 0 ≤ (G⁻¹ * leviMatrix (D.smulRight D)).trace.re
  rw [leviMatrix_covector_square, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have hp := hG.inv.posSemidef.dotProduct_mulVec_nonneg (star (partialCoeffs D))
  rw [star_star] at hp
  exact (Complex.nonneg_iff.mp hp).1

private theorem hessian_mul {f g : V → ℝ} {z : V}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    fderiv ℝ (fderiv ℝ (fun y ↦ f y * g y)) z =
      f z • fderiv ℝ (fderiv ℝ g) z + (fderiv ℝ f z).smulRight (fderiv ℝ g z) +
      (g z • fderiv ℝ (fderiv ℝ f) z + (fderiv ℝ g z).smulRight (fderiv ℝ f z)) := by
  have he : fderiv ℝ (fun y ↦ f y * g y) =ᶠ[𝓝 z]
      (fun y ↦ f y • fderiv ℝ g y + g y • fderiv ℝ f y) := by
    filter_upwards [(hf.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).eventually (by simp),
      (hg.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).eventually (by simp)] with y ha hb
    exact fderiv_fun_mul (ha.differentiableAt one_ne_zero) (hb.differentiableAt one_ne_zero)
  have hdf := hf.differentiableAt (by simp)
  have hdg := hg.differentiableAt (by simp)
  have hdf' := (hf.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).differentiableAt one_ne_zero
  have hdg' := (hg.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).differentiableAt one_ne_zero
  erw [he.fderiv_eq (𝕜 := ℝ), fderiv_fun_add (hdf.smul hdg') (hdg.smul hdf'),
    fderiv_smul hdf hdg', fderiv_smul hdg hdf']

private theorem cutoff_hessian {f g : V → ℝ} {z : V}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) (R : ℝ) :
    let D := (4 * R) • fderiv ℝ f z + f z • fderiv ℝ g z
    (2 * R) • (fderiv ℝ (fderiv ℝ (fun y ↦ f y * f y * g y)) z -
      f z ^ 2 • fderiv ℝ (fderiv ℝ g) z -
      (2 * f z * g z) • fderiv ℝ (fderiv ℝ f) z) +
      (16 * R ^ 2 - 4 * R * g z) • (fderiv ℝ f z).smulRight (fderiv ℝ f z) +
      f z ^ 2 • (fderiv ℝ g z).smulRight (fderiv ℝ g z) = D.smulRight D := by
  intro D
  have hd := hf.differentiableAt (by simp)
  rw [hessian_mul (hf.mul hf) hg, hessian_mul hf hf, fderiv_fun_mul hd hd]
  ext u v
  simp only [D,ContinuousLinearMap.smulRight_apply, _root_.add_apply,
    _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
  ring

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [T2Space X]
  {b g : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

private theorem contract_gradient (hg : IsKahler g) (f : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    let D := fderiv ℝ (f ∘ e.val.symm) z
    contract (metricMatrix g e z) (D.smulRight D) = gradientNormSq hg f (e.val.symm z) := by
  intro D
  change ((metricMatrix g e z)⁻¹ * leviMatrix (D.smulRight D)).trace.re = _
  rw [leviMatrix_covector_square, mul_vecMulVec, trace_vecMulVec, dotProduct_comm,
    ← trace_gradientForm_eq_normSq]
  exact (congrArg Complex.re (gradientForm_trace hg f e hz)).symm

private theorem contract_laplacian (hg : IsKahler g) (f : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    contract (metricMatrix g e z) (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z) =
      complexLaplacian hg f (e.val.symm z) :=
  (congrArg Complex.re (complexLaplacian_apply hg f e hz)).symm

/-- The square rule in the complex normalization of the Laplacian. -/
theorem complexLaplacian_mul_self (hg : IsKahler g) (f : FunR) (x : X) :
    complexLaplacian hg (f * f) x =
      2 * f x * complexLaplacian hg f x + 2 * gradientNormSq hg f x := by
  let e : Chart n X := ⟨chartAt V x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hf := smooth_in_chart f e hz
  have h := congrArg (contract (metricMatrix g e (e.val x))) (hessian_mul hf hf)
  change contract _ (fderiv ℝ (fderiv ℝ (⇑(f * f) ∘ e.val.symm)) _) = _ at h
  simp only [map_add, map_smul, smul_eq_mul, contract_laplacian hg _ e hz,
    contract_gradient hg _ e hz, Function.comp_apply, e.val.left_inv hx] at h
  linarith only [h]

private theorem cutoff_laplacian (hg : IsKahler g) (f S : FunR) (x : X) (R : ℝ) :
    0 ≤ 2 * R * (complexLaplacian hg (f * f * S) x -
      f x ^ 2 * complexLaplacian hg S x - 2 * f x * S x * complexLaplacian hg f x) +
      (16 * R ^ 2 - 4 * R * S x) * gradientNormSq hg f x +
      f x ^ 2 * gradientNormSq hg S x := by
  let e : Chart n X := ⟨chartAt V x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have he := cutoff_hessian (smooth_in_chart f e hz) (smooth_in_chart S e hz) R
  dsimp only at he
  have h' := contract_nonneg (metricMatrix_posDef hg e hz)
    ((4 * R) • fderiv ℝ (f ∘ e.val.symm) (e.val x) +
      (f ∘ e.val.symm) (e.val x) • fderiv ℝ (S ∘ e.val.symm) (e.val x))
  rw [← he] at h'
  change 0 ≤ contract _ ((2 * R) •
    (fderiv ℝ (fderiv ℝ (⇑(f * f * S) ∘ e.val.symm)) _ - _ - _) + _ + _) at h'
  rw [map_add, map_add, map_smul] at h'
  erw [_root_.map_sub (contract _) _ _, _root_.map_sub (contract _) _ _] at h'
  simp only [map_smul, smul_eq_mul, contract_laplacian hg _ e hz,
    contract_gradient hg _ e hz, Function.comp_apply, e.val.left_inv hx] at h'
  exact h'

private theorem trace_variation_nonneg (hg : IsKahler g) {a : ↥(closedForms n X)}
    {r : ℝ} (hp : IsKahler (b + r • a)) (x : X) :
    0 ≤ metricTrace hg b x + r * metricTrace hg a x := by
  have h := metricTrace_nonneg hg hp x
  rw [_root_.map_add, _root_.map_smul] at h
  exact h

private theorem cutoff_control (hb : IsKahler b) (f : FunR) {N : ℝ} (hN : 0 < N) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : ↥(closedForms n X)) (hg : IsKahler g) (x : X),
      f x ∈ Icc 0 1 → metricTrace hg b x ≤ N * n →
      -B ≤ complexLaplacian hg f x ∧ gradientNormSq hg f x ≤ B := by
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have ht : Tendsto (fun r : ℝ ↦ -r) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0 : ℝ)
  have hq' := ht.eventually (eventually_kahler_variation hb (ddC n X (f * f)))
  obtain ⟨r,hr,hp,hq⟩ := (hpos.and (((eventually_kahler_variation hb (ddC n X f)).and
    hq').filter_mono nhdsWithin_le_nhds)).exists
  let B := N * n / r
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨2 * B, by positivity, ?_⟩
  intro g hg x hf ht
  have h : 0 ≤ metricTrace hg b x + r * complexLaplacian hg f x :=
    trace_variation_nonneg hg hp x
  have h' : 0 ≤ metricTrace hg b x + (-r) * complexLaplacian hg (f * f) x :=
    trace_variation_nonneg hg hq x
  have hu : -complexLaplacian hg f x ≤ B :=
    (le_div_iff₀ hr).mpr (by linarith only [h,ht])
  have hv : complexLaplacian hg (f * f) x ≤ B :=
    (le_div_iff₀ hr).mpr (by linarith only [h',ht])
  rw [complexLaplacian_mul_self] at hv
  have hf' := (mul_le_mul_of_nonneg_left hu hf.1).trans
    (mul_le_of_le_one_left hB hf.2)
  constructor <;> linarith only [hv,hf',hu,hB]

private theorem young_cutoff {P Q F G f S d Y A B : ℝ}
    (hf : f ∈ Icc (0 : ℝ) 1) (hS : 0 ≤ S) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : -B ≤ F) (hG : G ≤ B)
    (h : 0 ≤ 2 * (1+S) * (P - f^2 * Q - 2 * f * S * F) +
      (16 * (1+S)^2 - 4 * (1+S) * S) * G + f^2 * (2 * (1+S) * Y))
    (he : d - Q ≤ A * (1+S) - Y) :
    f * f * d - P ≤ (A + 8 * B) * (1 + S) := by
  have hr : 0 < 1 + S := by positivity
  have h₁ : 0 ≤ P - f^2 * Q - 2 * f * S * F + (8 + 6 * S) * G + f^2 * Y :=
    nonneg_of_mul_nonneg_right
      (a := (2:ℝ) * (1+S)) (by linarith only [h]) (mul_pos zero_lt_two hr)
  have h₂ := mul_le_mul_of_nonneg_left he (sq_nonneg f)
  have h₃ := mul_le_mul_of_nonneg_left hF (show 0 ≤ 2 * f * S by
    have := hf.1
    positivity)
  have h₄ := mul_le_mul_of_nonneg_left hG (show 0 ≤ 8 + 6 * S by positivity)
  have h₅ := mul_le_mul_of_nonneg_right hf.2 (show 0 ≤ S * B by positivity)
  have h₆ := mul_le_of_le_one_left (show 0 ≤ A * (1+S) by positivity)
    (show f^2 ≤ 1 by nlinarith [hf.1,hf.2])
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

private theorem cutoff_heat (hg : IsKahler g) (f S : FunR) (x : X)
    {A B Y d : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : f x ∈ Icc 0 1) (hS : 0 ≤ S x) (hl : -B ≤ complexLaplacian hg f x)
    (hn : gradientNormSq hg f x ≤ B)
    (hk : gradientNormSq hg S x ≤ 2 * (1 + S x) * Y)
    (he : d - complexLaplacian hg S x ≤ A * (1 + S x) - Y) :
    f x * f x * d - complexLaplacian hg (f * f * S) x ≤ (A + 8 * B) * (1 + S x) := by
  exact young_cutoff hf hS hA hB hl hn
    ((cutoff_laplacian hg f S x (1 + S x)).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hk (sq_nonneg (f x))) _)) he

private theorem exists_cutoff {U : Set X} (hU : IsOpen U)
    (e : Chart n X) {L : Set V} (hL : IsCompact L)
    (hs : L ⊆ e.val.target) (hin : ∀ z ∈ L, e.val.symm z ∈ U) :
    ∃ (K : Set X) (f : FunR), IsCompact K ∧ K ⊆ U ∧
      (∀ x, f x ∈ Icc 0 1) ∧ (∀ x, x ∉ interior K → f x = 0) ∧
      ∀ z ∈ L, e.val.symm z ∈ K ∧ f (e.val.symm z) = 1 := by
  let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
  have hJ := (hL.image_of_continuousOn (e.val.continuousOn_symm.mono hs)).isClosed
  obtain ⟨W,hW,hJW,hWU⟩ := normal_exists_closure_subset hJ hU (image_subset_iff.mpr hin)
  have hd : Disjoint Wᶜ (e.val.symm '' L) := disjoint_left.mpr fun _ hn hy ↦ hn (hJW hy)
  obtain ⟨f,hzero,hone,hf⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤)
    𝓘(ℝ, V) hW.isClosed_compl hJ hd
  refine ⟨closure W,f,isClosed_closure.isCompact,hWU,hf,?_,?_⟩
  · exact fun x hx ↦ hzero (show x ∈ Wᶜ from fun h ↦ hx (interior_maximal subset_closure hW h))
  intro z hz
  have hy := mem_image_of_mem e.val.symm hz
  exact ⟨subset_closure (hJW hy), hone hy⟩

/-- The first chart derivative estimate for a global flow follows from a
local differential inequality for the uncut Calabi energy and a Kato bound.
The dissipation Y may depend on both space and time. No cutoff or
pointwise estimate of S is assumed. -/
theorem chart_derivative_bound_of_calabi_evolution (hb : IsKahler b)
    {U : Set X} (hU : IsOpen U) (e : Chart n X) {L : Set V} (hL : IsCompact L)
    (hs : L ⊆ e.val.target) (hin : ∀ z ∈ L, e.val.symm z ∈ U)
    {N A : ℝ} (hN : 0 < N) (hA : 0 ≤ A) :
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ, ∀ (T : ℝ)
      (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
      (∀ t ∈ Ico 0 T, ∀ (j : Chart n X) z, z ∈ j.val.target → j.val.symm z ∈ U →
        ∀ v : V, N⁻¹ * b.val j z ![v, Complex.I • v] ≤ (w t).val j z ![v, Complex.I • v] ∧
          (w t).val j z ![v, Complex.I • v] ≤ N * b.val j z ![v, Complex.I • v]) →
      (∀ t (ht : t ∈ Ioo 0 T), ∀ x ∈ U,
        let hg := hw.2.2.choose t ⟨ht.1.le,ht.2⟩
        let S := calabiFunction hb hg
        let j : Chart n X := ⟨chartAt V x, chart_mem_atlas _ _⟩
        ∃ Y : ℝ, gradientNormSq hg S x ≤ 2 * (1 + S x) * Y ∧
          deriv (fun s ↦ calabiEnergy b (w s) j (j.val x)) t -
            complexLaplacian hg S x ≤ A * (1 + S x) - Y) →
      ∀ t ∈ Ico 0 T, ∀ z ∈ L,
        ‖iteratedFDeriv ℝ 1 ((w t).val e) z‖ ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t → ‖iteratedFDeriv ℝ 1 ((w t).val e) z‖ ≤ C ε) := by
  classical
  obtain ⟨K,f,hK,hKU,hf,hzero,hone⟩ := exists_cutoff hU e hL hs hin
  obtain ⟨B,hB,hbound⟩ := cutoff_control hb f hN
  obtain ⟨C,hC⟩ := chart_derivative_bound_of_calabi_cutoff_heat hb hK e hL hs
    (fun z hz ↦ (hone z hz).1) hN (A := A + 8 * B) (by positivity)
  refine ⟨C, ?_⟩
  intro w₀ h₀
  obtain ⟨C₀,H⟩ := hC w₀ h₀
  refine ⟨C₀, ?_⟩
  intro T w hw hc he
  let S := fun t ↦ if ht : t ∈ Ico 0 T then calabiFunction hb (hw.2.2.choose t ht) else 0
  have hS (t : ℝ) (ht : t ∈ Ico 0 T) : S t = calabiFunction hb (hw.2.2.choose t ht) :=
    dite_eq_left ht
  let u := fun t ↦ f * f * S t
  have hu (t : ℝ) (x : X) : u t x = f x * f x * S t x := rfl
  refine H T w hw (fun t ht j z hz hx ↦ hc t ht j z hz (hKU hx)) u ?_ ?_ ?_ ?_ ?_
  · have hcont : ContinuousOn (fun p : X × ℝ ↦ S p.2 p.1) (univ ×ˢ Ico 0 T) := by
      apply glue_continuity (n := n)
      intro j
      apply (hw.1.locallySmooth_calabiEnergy hw.2.2.choose hb j).continuousOn.congr
      intro p hp
      change S p.1 (j.val.symm p.2) = calabiEnergy b (w p.1) j p.2
      rw [hS p.1 hp.1, calabiFunction_apply hb _ j hp.2]
    have hf' : Continuous (fun p : X × ℝ ↦ f p.1) :=
      f.contMDiff.continuous.comp continuous_fst
    exact ((hf'.mul hf').continuousOn.mul (hcont.mono (prod_mono_left (subset_univ K))))
  · intro t ht x _
    rw [hu,hS t ht]
    have hn := calabiFunction_nonneg hb (hw.2.2.choose t ht) x
    exact ⟨mul_nonneg (mul_self_nonneg _) hn, mul_le_of_le_one_left hn
      ((mul_le_of_le_one_right (hf x).1 (hf x).2).trans (hf x).2)⟩
  · intro t _ x _ hx
    rw [hu,hzero x hx,zero_mul,zero_mul]
  · intro t ht z hz
    rw [hu,(hone z hz).2,hS t ht,one_mul,one_mul,calabiFunction_apply hb _ e (hs hz)]
  intro t ht x hx
  have hxU := hKU (interior_subset hx)
  let j : Chart n X := ⟨chartAt V x, chart_mem_atlas _ _⟩
  have hxj : x ∈ j.val.source := mem_chart_source _ _
  have hz := j.val.map_source hxj
  have hx' : j.val.symm (j.val x) ∈ U := by rwa [j.val.left_inv hxj]
  have ht' : t ∈ Ico (0 : ℝ) T := ⟨ht.1.le,ht.2⟩
  have hg := hw.2.2.choose t ht'
  have htr : metricTrace hg b x ≤ N * n := by
    have h := metricTrace_le_of_form_le hg j hz (N := N) (g := b)
      (fun v ↦ (inv_mul_le_iff₀ hN).mp (hc t ht' j _ hz hx' v).1)
    rwa [j.val.left_inv hxj] at h
  obtain ⟨hl,hn⟩ := hbound _ hg x (hf x) htr
  obtain ⟨Y,hk,hev⟩ := he t ht x hxU
  have htN := Ico_mem_nhds ht.1 ht.2
  have hd := ((timeSmooth (hw.1.locallySmooth_calabiEnergy hw.2.2.choose hb j) hz).differentiableOn
    (by simp) t ht').differentiableAt htN
  have heq : (fun s ↦ u s x) =ᶠ[𝓝 t] fun s ↦
      f x * f x * calabiEnergy b (w s) j (j.val x) := by
    filter_upwards [htN] with s hst
    rw [hu,hS s hst]
    rfl
  have hdu := (hd.hasDerivAt.const_mul (f x * f x)).congr_of_eventuallyEq heq
  refine ⟨hdu.differentiableAt, ?_⟩
  rw [hdu.deriv,show u t = f * f * calabiFunction hb hg by unfold u; rw [hS t ht']]
  exact cutoff_heat hg f _ x hA hB (hf x) (calabiFunction_nonneg hb hg x) hl hn hk hev

end KAWA
