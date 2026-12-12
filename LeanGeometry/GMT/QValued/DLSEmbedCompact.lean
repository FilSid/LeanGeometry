module

public import LeanGeometry.GMT.QValued.DLSEmbedHolder
public import LeanGeometry.GMT.QValued.DLSEmbedAscoli
import LeanGeometry.GMT.QValued.IntrinsicEnergy
import TauCeti.Data.ENNReal.Inv

/-! # DLS Proposition 2.11(iii) with corrected compactness

The Hölder bound at 1 - m/p is valid. Compactness holds for every
smaller positive exponent. We use uniform convergence together with
convergence of difference seminorms after all nonexpansive maps to a
normed group. This includes the distance probes and any isometric
Banach realization. The endpoint failure is in DLSEndpointCounterexample.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter TauCeti TopologicalSpace Metric
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric

variable {n Q : ℕ} {Ω : Opens (Source (n+1))} {p : ℝ≥0∞}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "X" => Source (n+1)
local notation "μ" => volume.restrict (Ω : Set X)
universe u v

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma holder_point_bound [Fact (1 ≤ p)] (hb : Bornology.IsBounded (Ω : Set X))
    {α L : ℝ} (hα : 0 < α) (hL : 0 ≤ L) {f : X → Sym E Q} (P : Sym E Q)
    (hf : MemLp (fun x => matchingDist (f x) P) p μ) {g : X → Sym E Q}
    (he : f =ᵐ[μ] g)
    (hh : ∀ x ∈ Ω, ∀ y ∈ Ω, matchingDist (g x) (g y) ≤ L * dist x y ^ α)
    {R : ℝ} (hR : 0 < R) (hR' : ∀ x ∈ Ω, ‖x‖ ≤ R) {x : X} (hx : x ∈ Ω) :
    matchingDist (g x) P ≤ L * (R + R)^α +
      (eLpNorm (fun y => matchingDist (f y) P) p μ).toReal / ((μ univ).toReal ^ (1/p.toReal)) := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hμ : μ univ ≠ 0 := by
    rw [Measure.restrict_apply_univ]
    exact (Ω.isOpen.measure_pos volume ⟨x,hx⟩).ne'
  let : NeZero μ := ⟨fun h => hμ (by rw [h]; rfl)⟩
  have hp : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  let D := L * (R + R)^α
  let d := matchingDist (g x) P
  have hD : 0 ≤ D := by unfold D; positivity
  have hd : 0 ≤ d := dist_nonneg (x := g x) (y := P)
  have hpt : ‖Lp.const p μ d‖ ≤ ‖Lp.const p μ D + hf.toLp _‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_const p μ d,Lp.coeFn_add (Lp.const p μ D) (hf.toLp _),
      Lp.coeFn_const p μ D,hf.coeFn_toLp,he,ae_restrict_mem Ω.isOpen.measurableSet]
      with y hy hsum hy' heq hfg hyΩ
    rw [hy,hsum,Pi.add_apply,hy',heq,hfg,Function.const_apply,Function.const_apply,
      Real.norm_of_nonneg hd,Real.norm_eq_abs]
    refine (matchingDist_triangle _ (g y) P).trans
      ((add_le_add_left ((hh x hx y hyΩ).trans ?_) _).trans (le_abs_self _))
    apply mul_le_mul_of_nonneg_left _ hL
    exact Real.rpow_le_rpow dist_nonneg
      ((dist_le_norm_add_norm x y).trans (add_le_add (hR' x hx) (hR' y hyΩ))) hα.le
  have hpt' := hpt.trans (norm_add_le _ _)
  rw [Lp.norm_const _ _ _ hp0,Lp.norm_const _ _ _ hp0,Real.norm_of_nonneg hd,
    Real.norm_of_nonneg hD,Lp.norm_toLp] at hpt'
  have hpos := Real.rpow_pos_of_pos (ENNReal.toReal_pos hμ (measure_ne_top _ _)) (1/p.toReal)
  apply (sub_le_iff_le_add'.mp ?_)
  apply (le_div_iff₀ hpos).mpr
  rw [sub_mul]
  rw [measureReal_def] at hpt'
  exact sub_le_iff_le_add'.mpr hpt'

/-- Continuous endpoint embedding with a single constant for both the
uniform norm and the Hölder seminorm. The conclusion holds for the
canonical a.e. representative and every reference point P. -/
theorem dls_supercritical_embedding (hb : Bornology.IsBounded (Ω : Set X))
    (h : IsDLSLipschitzDomain Ω) (hp : ↑(n+1 : ℕ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [FiniteDimensional ℝ F] {Q : ℕ} (f : X → Sym F Q), MemMetricSobolev Ω p f →
        ∃ b, IsLeastSobolevBound Ω p f b ∧ f =ᵐ[μ] dlsEssentialRep f ∧
          ∀ (P : Sym F Q), ∀ x ∈ Ω,
            matchingDist (dlsEssentialRep f x) P ≤ C * dlsSobolevSize Ω p f b P ∧
            ∀ y ∈ Ω, matchingDist (dlsEssentialRep f x) (dlsEssentialRep f y) ≤
              C * dlsSobolevSize Ω p f b P * dist x y ^ (1 - ↑(n+1 : ℕ) / p).toReal := by
  let : Fact (1 ≤ p) := ⟨le_trans (by simp) hp.le⟩
  obtain ⟨K,hK,hk⟩ := dls_supercritical_holder.{u} hb h hp
  obtain ⟨R,hR,hr⟩ := hb.exists_pos_norm_le
  let α := (1 - ↑(n+1 : ℕ) / p).toReal
  have hα : 0 < α := NNReal.coe_pos.mpr (ENNReal.toNNReal_one_sub_div_pos hp)
  let d := (μ univ).toReal ^ (1/p.toReal)
  have hd : 0 ≤ d := by unfold d; positivity
  let C := max K (K * (R+R)^α + d⁻¹)
  refine ⟨C,hK.trans_le (le_max_left _ _),?_⟩
  intro F _ _ _ Q f hf
  obtain ⟨b,hb'⟩ := hf.exists_least_bound Ω.isOpen hb
  refine ⟨b,hb',(hk f b (f 0) hb'.1).1,fun P x hx => ?_⟩
  obtain ⟨he,hh⟩ := hk f b P hb'.1
  let S := dlsSobolevSize Ω p f b P
  have hle : (eLpNorm (fun y => matchingDist (f y) P) p μ).toReal ≤ S :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have hS := ENNReal.toReal_nonneg.trans hle
  constructor
  · apply (holder_point_bound hb hα (mul_nonneg hK.le hS) P
      (hb'.1.2 P).1 he hh hR hr hx).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show K * (R+R)^α + d⁻¹ ≤ C from le_max_right _ _) hS)
    rw [add_mul,mul_right_comm K,div_eq_mul_inv,mul_comm d⁻¹]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hd))
  · intro y hy
    exact (hh x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hS) (Real.rpow_nonneg dist_nonneg _))

/-- Corrected compactness in DLS Proposition 2.11(iii) and Remark 4.7.
One subsequence converges uniformly and in every Hölder exponent
0 < β < 1 - (n+1)/p. The seminorms of the differences are tested
simultaneously against all 1-Lipschitz maps to any normed group. -/
theorem dls_proposition_2_11_iii_corrected (hb : Bornology.IsBounded (Ω : Set X))
    (h : IsDLSLipschitzDomain Ω) (hp : ↑(n+1 : ℕ) < p)
    (f : ℕ → X → Sym E Q) (b : ℕ → Fin (n+1) → X → ℝ) (P : Sym E Q) (M : ℝ)
    (hf : ∀ k, MemMetricSobolev Ω p (f k)) (hleast : ∀ k, IsLeastSobolevBound Ω p (f k) (b k))
    (hM : ∀ k, dlsSobolevSize Ω p (f k) (b k) P ≤ M) :
    (∀ k, f k =ᵐ[μ] dlsEssentialRep (f k)) ∧
    ∃ (σ : ℕ → ℕ) (g : X → Sym E Q), StrictMono σ ∧
      TendstoUniformlyOn (fun k => dlsEssentialRep (f (σ k))) g atTop (Ω : Set X) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Ω, ∀ y ∈ Ω,
        matchingDist (g x) (g y) ≤ K * dist x y ^ (1 - ↑(n+1 : ℕ) / p).toReal) ∧
      ∀ β : ℝ, 0 < β → β < (1 - ↑(n+1 : ℕ) / p).toReal → ∀ ε : ℝ, 0 < ε →
        ∀ {Z : Type v} [NormedAddCommGroup Z], ∀ᶠ k in atTop,
          ∀ F : Sym E Q → Z, LipschitzWith 1 F → ∀ x ∈ Ω, ∀ y ∈ Ω,
            ‖(F (dlsEssentialRep (f (σ k)) x) - F (g x)) -
             (F (dlsEssentialRep (f (σ k)) y) - F (g y))‖ ≤ ε * dist x y ^ β := by
  let : ProperSpace (Sym E Q) := matching_properSpace
  let α := (1 - ↑(n+1 : ℕ) / p).toReal
  have hα : 0 < α := NNReal.coe_pos.mpr (ENNReal.toNNReal_one_sub_div_pos hp)
  obtain ⟨C,hC,hc⟩ := dls_supercritical_embedding hb h hp
  choose B hB he hw using fun k => hc (f k) (hf k)
  have hM0 : 0 ≤ M := by
    apply le_trans _ (hM 0)
    exact add_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have hsize (k : ℕ) : C * dlsSobolevSize Ω p (f k) (B k) P ≤ C * M := by
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply le_trans _ (hM k)
    unfold dlsSobolevSize
    exact le_of_eq (congrArg (_ + ·) (Finset.sum_congr rfl fun j _ =>
      congrArg ENNReal.toReal (eLpNorm_congr_ae ((hB k).ae_eq (hleast k) j))))
  have hh (k : ℕ) : ∀ x ∈ Ω, ∀ y ∈ Ω,
      dist (dlsEssentialRep (f k) x) (dlsEssentialRep (f k) y) ≤ C * M * dist x y ^ α :=
    fun x hx y hy => ((hw k P x hx).2 y hy).trans
      (mul_le_mul_of_nonneg_right (hsize k) (Real.rpow_nonneg dist_nonneg _))
  obtain ⟨σ,g,hσ,hlim,hg⟩ := dls_holder_compact (f := fun k => dlsEssentialRep (f k))
    P hb.isCompact_closure (mul_nonneg hC.le hM0) hα
    (fun k x hx => (hw k P x hx).1.trans (hsize k)) hh
  refine ⟨he,σ,g,hσ,hlim,⟨C*M,mul_nonneg hC.le hM0,hg⟩,?_⟩
  intro β hβ hβα ε hε Z _
  exact dls_holder_interpolation (mul_nonneg hC.le hM0) (fun k => hh (σ k)) hlim hβ hβα hε

end LeanGeometry.QValued
