module

public import LeanGeometry.GMT.QValued.DLSEmbedProbe
public import LeanGeometry.GMT.QValued.DLSTraceChartGeometry
public import LeanGeometry.GMT.QValued.DLSMorrey
import LeanGeometry.GMT.QValued.DLSEmbedExtension
import TauCeti.Analysis.Sobolev.W1p.InteriorMorrey
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Data.ENNReal.Inv

/-! # The endpoint Hölder bound in DLS Proposition 2.11(iii)

For m = n + 1 and m < p ≤ ∞, extension and the scalar Morrey estimate
control every centered distance probe. Passing to the essential
representative gives the asserted exponent 1 - m/p including exponent
one at p = ∞. Compactness requires a strict decrease of the exponent.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter TauCeti TopologicalSpace Metric
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric

variable {n : ℕ} {Ω : Opens (Source (n+1))} {p : ℝ≥0∞}
local notation "X" => Source (n+1)
local notation "μ" => volume.restrict (Ω : Set X)
universe u

private lemma scalar_holder [Fact (1 ≤ p)] (hb : Bornology.IsBounded (Ω : Set X))
    (h : IsDLSLipschitzDomain Ω) (hp : ↑(n+1 : ℕ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : W1p volume Ω p, ∃ g : X → ℝ,
      (W1p.value w : X → ℝ) =ᵐ[μ] g ∧ ∀ x ∈ Ω, ∀ y ∈ Ω,
        dist (g x) (g y) ≤ C * ‖w‖ * dist x y ^ (1 - ↑(n+1 : ℕ) / p).toReal := by
  have hf : Module.finrank ℝ X = n+1 := by simp [Source]
  obtain ⟨C,hC,he⟩ := dls_w1p_extension_bound (p := p) hb h.charts
  obtain ⟨D,hD,hd⟩ := W1p.exists_holderOnWith_preciseRepresentative (mu := volume)
    (E := X) (p := p) (by rwa [hf])
  obtain ⟨R,_,hR⟩ := hb.exists_pos_norm_le
  have hdiam : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ R + R :=
    fun x hx y hy => (dist_le_norm_add_norm x y).trans (add_le_add (hR x hx) (hR y hy))
  refine ⟨D * C,by positivity,fun w => ?_⟩
  obtain ⟨u,hu,hu'⟩ := he w
  have ha := W1p.ae_eq_preciseRepresentative u
  simp only [Opens.coe_top,Measure.restrict_univ] at ha
  refine ⟨_,hu.symm.trans (ae_restrict_of_ae ha),fun x hx y hy => ?_⟩
  have hxy := (hd u hdiam (by simp)).dist_le hx hy
  rw [hf,ENNReal.coe_toNNReal_eq_toReal,Real.coe_toNNReal _ (by positivity)] at hxy
  rw [mul_assoc D C]
  exact hxy.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((W1p.norm_gradient_le u).trans hu') hD.le)
    (Real.rpow_nonneg dist_nonneg _))

/-- The continuous Hölder inclusion in Proposition 2.11(iii), at the endpoint
α = 1 - (n+1)/p. The same representative and constant work for all probes. -/
theorem dls_supercritical_holder (hb : Bornology.IsBounded (Ω : Set X))
    (h : IsDLSLipschitzDomain Ω) (hp : ↑(n+1 : ℕ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {Q : ℕ} (f : X → Sym E Q) (b : Fin (n+1) → X → ℝ)
      (P : Sym E Q), IsSobolevBound Ω p f b → f =ᵐ[μ] dlsEssentialRep f ∧
        ∀ x ∈ Ω, ∀ y ∈ Ω, matchingDist (dlsEssentialRep f x) (dlsEssentialRep f y) ≤
          C * dlsSobolevSize Ω p f b P * dist x y ^ (1 - ↑(n+1 : ℕ) / p).toReal := by
  let : Fact (1 ≤ p) := ⟨le_trans (by simp) hp.le⟩
  obtain ⟨C,hC,hk⟩ := scalar_holder hb h hp
  refine ⟨C,hC,?_⟩
  intro E _ _ _ Q f b P hf
  let : ProperSpace (Sym E Q) := matching_properSpace
  let : Nonempty (Sym E Q) := ⟨f 0⟩
  let T := denseSeq (Sym E Q)
  have hα : 0 < (1 - ↑(n+1 : ℕ) / p).toReal := by
    rw [← ENNReal.coe_toNNReal_eq_toReal]
    exact NNReal.coe_pos.mpr (ENNReal.toNNReal_one_sub_div_pos hp)
  have ht (i : ℕ) : ∃ g : X → ℝ,
      (fun x => matchingDist (f x) (T i)) =ᵐ[μ] g ∧ ∀ x ∈ Ω, ∀ y ∈ Ω,
        dist (g x) (g y) ≤ C * dlsSobolevSize Ω p f b P *
          dist x y ^ (1 - ↑(n+1 : ℕ) / p).toReal := by
    obtain ⟨w,hw,hw'⟩ := hf.centered_probe hb P (T i)
    obtain ⟨g,hg,hg'⟩ := hk w
    refine ⟨fun x => g x + matchingDist P (T i),?_,fun x hx y hy => ?_⟩
    · filter_upwards [hw,hg] with x hx hx'
      exact (sub_eq_iff_eq_add.mp (hx.symm.trans hx'))
    rw [dist_add_right]
    exact (hg' x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw' hC.le) (Real.rpow_nonneg dist_nonneg _))
  choose g he hg using ht
  exact dls_holder_of_dense_probes Ω.isOpen hα T (denseRange_denseSeq _) f g he hg

end LeanGeometry.QValued
