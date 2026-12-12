module

public import LeanGeometry.GMT.QValued.DLSLipschitzTest
import TauCeti.Analysis.Sobolev.W1p.DirichletGrowth
import LeanGeometry.GMT.QValued.WeakPartial
import LeanGeometry.GMT.QValued.DLSBoundaryReconstruction
import LeanGeometry.GMT.QValued.IntrinsicEnergy

/-! # A quantitative comparison for Sobolev compositions

For the maximum principle of DLS, Proposition 3.5. A joint bound on the
distance after composition and the oscillation of a scalar function
gives a joint bound on their squared Dirichlet integrals. Testing with
both signs avoids differentiating the retraction on its nonsmooth locus.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory TopologicalSpace Filter Set Metric Bornology
open scoped NNReal ENNReal
attribute [local instance] matchingMetric

variable {m Q R : ℕ} {Ω : Opens (Source m)} {p : ℝ≥0∞}
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f : Source m → Sym E Q} {b : Fin m → Source m → ℝ}
  {θ : Sym E Q → Sym F R} {ψ : Sym E Q → ℝ}

local notation "μ" => volume.restrict (Ω : Set (Source m))

private theorem partial_le_bound (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p)
    {u g : Source m → ℝ} (hu : DLSScalarBound Ω p u b)
    {j : Fin m} (hg : MemLp g p μ) (hd : IsWeakPartial Ω u g j) :
    ∀ᵐ x ∂μ, |g x| ≤ b j x := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨w,hw,hw',hle⟩ := hu.2 j
  filter_upwards [IsWeakPartial.ae_eq Ω.isOpen hd hw' (hg.integrable hp) (hw.integrable hp),
    hle] with x hx hy
  rwa [hx]

variable (h : ∀ a b, dist (θ a) (θ b) + dist (ψ a) (ψ b) ≤ dist a b)
include h

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
private theorem lipschitz_sum_tests (T : Sym F R) :
    LipschitzWith 1 (fun a => matchingDist (θ a) T + ψ a) ∧
    LipschitzWith 1 (fun a => matchingDist (θ a) T - ψ a) := by
  constructor
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul]
    exact (dist_add_add_le _ _ _ _).trans
      ((add_le_add_left (dist_dist_dist_le_left (θ x) (θ y) T) _).trans (h x y))
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul]
    exact (dist_sub_sub_le _ _ _ _).trans
      ((add_le_add_left (dist_dist_dist_le_left (θ x) (θ y) T) _).trans (h x y))

/-- Composition preserves Sobolev membership, and the scalar part uses
only the portion of each directional bound left over by the metric part. -/
theorem dls_sobolev_joint_bound (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p)
    (hf : IsSobolevBound Ω p f b) :
    MemMetricSobolev Ω p (θ ∘ f) ∧
      ∃ g : Fin m → Source m → ℝ, MemLp (ψ ∘ f) p μ ∧
        (∀ j, MemLp (g j) p μ ∧ IsWeakPartial Ω (ψ ∘ f) (g j) j) ∧
        IsSobolevBound Ω p (θ ∘ f) (fun j x => b j x - |g j x|) := by
  have hψ : LipschitzWith 1 ψ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul]
    exact (le_add_of_nonneg_left dist_nonneg).trans (h x y)
  have hθ : LipschitzWith 1 θ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul]
    exact (le_add_of_nonneg_right dist_nonneg).trans (h x y)
  have test (φ : Sym E Q → ℝ) (hφ : LipschitzWith 1 φ) :
      DLSScalarBound Ω p (φ ∘ f) b := by
    simpa only [NNReal.coe_one,one_mul,Function.comp_def] using
      hf.lipschitz_test (Ω := Ω) hp hb hφ
  obtain ⟨hu,hu'⟩ := test ψ hψ
  choose g hg hd he using hu'
  suffices hbound : IsSobolevBound Ω p (θ ∘ f) (fun j x => b j x - |g j x|) by
    refine ⟨⟨hp,?_,_,hbound⟩,g,hu,fun j => ⟨hg j,hd j⟩,hbound⟩
    let : ProperSpace (Sym F R) := matching_properSpace
    let : Nonempty (Sym F R) := ⟨θ (f 0)⟩
    let : MeasurableSpace (Sym F R) := borel _
    let : BorelSpace (Sym F R) := ⟨rfl⟩
    exact dls_aemeasurable_of_dense_probes (denseSeq _) (denseRange_denseSeq _) _
      (fun i => (hbound.2 _).1.aemeasurable)
  refine ⟨fun j => ⟨(hf.1 j).1.sub (hg j).abs,?_⟩,fun T => ?_⟩
  · filter_upwards [he j] with x hx using sub_nonneg.mpr hx
  have hl : LipschitzWith 1 (fun a => matchingDist (θ a) T) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (dist_dist_dist_le_left (θ x) (θ y) T).trans (hθ.dist_le_mul x y)
  obtain ⟨hv,hv'⟩ := test _ hl
  refine ⟨hv,fun j => ?_⟩
  obtain ⟨k,hk,hk',_⟩ := hv' j
  refine ⟨k,hk,hk',?_⟩
  have h₁ := hk'.line (Ω := Ω) hp hv hk
  have h₂ := (hd j).line (Ω := Ω) hp hu (hg j)
  obtain ⟨hl₁,hl₂⟩ := lipschitz_sum_tests h T
  have hplus := partial_le_bound hb hp (test _ hl₁) (hk.add (hg j))
    (dls_partial_of_line (h₁.add h₂))
  have hminus := partial_le_bound hb hp (test _ hl₂) (hk.sub (hg j))
    (dls_partial_of_line (h₁.sub h₂))
  filter_upwards [hplus,hminus] with x hx hy
  simp only [Pi.add_apply,Pi.sub_apply,abs_le] at hx hy
  rw [le_sub_iff_add_le]
  rcases le_total 0 (g j x) with hpos | hneg
  · rw [abs_of_nonneg hpos,← le_sub_iff_add_le,abs_le]
    constructor <;> linarith
  · rw [abs_of_nonpos hneg,← le_sub_iff_add_le,abs_le]
    constructor <;> linarith

/-- The energy lost under a contraction controls that of a scalar test
when the two component distances add up to at most the original distance. -/
theorem dls_joint_energy_le (hb : IsBounded (Ω : Set (Source m))) {D : ℝ}
    (hf : HasDirichletEnergy Ω f D) :
    ∃ (e : ℝ) (w : TauCeti.W1p volume Ω 2), HasDirichletEnergy Ω (θ ∘ f) e ∧
      (TauCeti.W1p.valueL w : Source m → ℝ) =ᵐ[μ] ψ ∘ f ∧
      e + (∫ x in (Ω : Set (Source m)), ‖TauCeti.W1p.gradient w x‖ ^ 2) ≤ D := by
  obtain ⟨_,b,hb',rfl⟩ := hf
  obtain ⟨hθ,g,hu,hg,hc⟩ := dls_sobolev_joint_bound h hb (by norm_num) hb'.1
  obtain ⟨c,hl⟩ := hθ.exists_least_bound Ω.isOpen hb
  obtain ⟨w,hw,hw'⟩ := dls_w1p_of_weak_partials (Ω := Ω) hu
    (fun j => (hg j).1) (fun j => (hg j).2)
  refine ⟨_,w,⟨hθ,c,hl,rfl⟩,hw,?_⟩
  have hci : Integrable (fun x => ∑ j, (c j x)^2) μ :=
    integrable_finsetSum Finset.univ fun j _ => (hl.1.1 j).1.integrable_sq
  have hbi : Integrable (fun x => ∑ j, (b j x)^2) μ :=
    integrable_finsetSum Finset.univ fun j _ => (hb'.1.1 j).1.integrable_sq
  have hwi := (MeasureTheory.Lp.memLp (TauCeti.W1p.gradient w)).norm.integrable_sq
  rw [← integral_add hci hwi]
  apply integral_mono_ae (hci.add hwi) hbi
  filter_upwards [ae_all_iff.mpr hw',ae_all_iff.mpr (hl.2 _ hc),
    ae_all_iff.mpr fun j => (hl.1.1 j).2] with x hx hy hz
  simp only [Pi.add_apply, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hc0 : 0 ≤ c j x := hz j
  have hle : c j x + |g j x| ≤ b j x := le_sub_iff_add_le.mp (hy j)
  have he : (TauCeti.W1p.gradient w x).ofLp j = g j x := hx j
  rw [he]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hle 2)
  nlinarith [mul_nonneg hc0 (abs_nonneg (g j x))]

end LeanGeometry.QValued
