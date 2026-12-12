module

public import LeanGeometry.GMT.QValued.DLSPoincareFrame
public import LeanGeometry.GMT.QValued.DLSPoincareDomain
public import LeanGeometry.GMT.QValued.DLSPoincareAtlas
import LeanGeometry.GMT.QValued.DLSPoincareGlue
import LeanGeometry.GMT.QValued.DLSPoincareChart

/-!
# DLS 2.12 / 4.9 on connected Riemannian Lipschitz domains

We use the compact-closure interpretation of boundedness in the finite
cover argument of Proposition 4.9, Step 5. The ambient manifold need not be
complete. The estimate is uniform in the orthonormal frame and contains
the endpoint p = 1. The center is an actual unordered Q-tuple.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Set Metric TopologicalSpace Bundle FiberBundle TauCeti
open scoped NNReal ENNReal Topology Manifold RealInnerProductSpace

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Source (m+1)) M]
    [IsManifold 𝓘(ℝ, Source (m+1)) 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Source (m+1)) x)]
    [IsContinuousRiemannianBundle (Source (m+1)) (fun x : M => TangentSpace 𝓘(ℝ, Source (m+1)) x)]
local notation "X" => Source (m+1)
local notation "J" => 𝓘(ℝ, X)
local notation "vol" => riemannianVolume J M

attribute [local instance] matchingMetric
variable {n Q : ℕ} {U : Set M} {p q : ℝ≥0}

/-- Index the family of all Sobolev data, including all admissible frames,
to ensure the constant in the finite-cover argument is uniform. -/
private structure FrameFamily (m n Q : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Source (m+1)) M] [IsManifold 𝓘(ℝ, Source (m+1)) 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Source (m+1)) x)]
    [IsContinuousRiemannianBundle (Source (m+1))
      (fun x : M => TangentSpace 𝓘(ℝ, Source (m+1)) x)] (U : Set M) (p : ℝ≥0) where
  frame : ∀ x : M, TangentSpace 𝓘(ℝ, Source (m+1)) x ≃ₗᵢ[ℝ] Source (m+1)
  f : M → Sym (Source n) Q
  G : Sym (Source n) Q → M → Source (m+1)
  b : Fin (m+1) → M → ℝ
  hG : DLSFrameGradients frame U p f G
  hb : DLSFrameBound U p G b

private def frameEstimate (m n Q : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Source (m+1)) M] [IsManifold 𝓘(ℝ, Source (m+1)) 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Source (m+1)) x)]
    [IsContinuousRiemannianBundle (Source (m+1))
      (fun x : M => TangentSpace 𝓘(ℝ, Source (m+1)) x)] (U : Set M) (p q : ℝ≥0) (V : Set M) :
    Prop :=
  let μ := (riemannianVolume 𝓘(ℝ, Source (m+1)) M).restrict U
  DLSLocalPoincare μ q (fun i : FrameFamily m n Q U p => i.f)
    (fun i => eLpNorm (dlsFrameSize i.b) p μ) V

set_option maxHeartbeats 800000 in
private theorem riemannian_local_estimate (Q n : ℕ) [NeZero Q] [NeZero n]
    (hp : 1 ≤ p) (hm : p ≤ ↑(m+1 : ℕ)) (hq : 1 ≤ q)
    (hsub : (p : ℝ)⁻¹ - ((m+1 : ℕ) : ℝ)⁻¹ ≤ (q : ℝ)⁻¹)
    (a : M) {V : Set M} (ho : IsOpen V) (hne : V.Nonempty) (hs : V ⊆ U)
    (hk : IsCompact (closure V)) (ha : closure V ⊆ (chartAt X a).source)
    (W : Opens X) (he : (chartAt X a) '' V = (W : Set X))
    (hc : IsConnected (W : Set X)) (hl : IsDLSLipschitzDomain W) :
    frameEstimate m n Q U p q V := by
  have hbw : Bornology.IsBounded (W : Set X) := by
    rw [← he]
    exact (hk.image_of_continuousOn ((chartAt X a).continuousOn.mono ha)).isBounded.subset
      (image_mono subset_closure)
  obtain ⟨A,B,hA,hB,hd⟩ := dls_riemannian_chart_bounds a ho hne hs hk ha p q
  obtain ⟨C,hC,hD⟩ := dls_poincare_domain Q n hbw hc hl hp hm hq hsub
  refine ⟨A * (ENNReal.ofReal C * B),by finiteness,fun i => ?_⟩
  obtain ⟨hne',c,hc',hgrad⟩ := hd i.frame i.f i.G i.b i.hG i.hb
  rw [he] at hc' hgrad hne'
  obtain ⟨T,hT,hq'⟩ := hD _ c hc'
  have hct : eLpNorm (fun y => matchingDist (i.f ((chartAt X a).symm y)) T) q
      (volume.restrict (W : Set X)) ≤ ENNReal.ofReal C *
      eLpNorm (dlsGradientSize c) p (volume.restrict (W : Set X)) := by
    have hl' := ENNReal.ofReal_le_ofReal hq'
    rw [ENNReal.ofReal_toReal hT.eLpNorm_ne_top,ENNReal.ofReal_mul hC,
      ENNReal.ofReal_toReal hc'.memLp_gradientSize.eLpNorm_ne_top] at hl'
    exact hl'
  refine ⟨T,?_⟩
  rw [Measure.restrict_restrict_of_subset hs,mul_assoc A,mul_assoc (ENNReal.ofReal C)]
  exact (hne' T).trans (mul_le_mul_right (hct.trans (mul_le_mul_right hgrad _)) _)

variable [T2Space M]

private theorem riemannian_global_estimate (Q n : ℕ) [NeZero Q] [NeZero n]
    (ho : IsOpen U) (hc : IsConnected U) (hk : IsCompact (closure U))
    (hl : IsDLSRiemannianLipschitzDomain m U)
    (hp : 1 ≤ p) (hm : p ≤ ↑(m+1 : ℕ)) (hq : 1 ≤ q)
    (hsub : (p : ℝ)⁻¹ - ((m+1 : ℕ) : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) :
    frameEstimate m n Q U p q U := by
  apply dls_poincare_of_local (by exact_mod_cast hq) ENNReal.coe_ne_top
    (fun i T => (i.hG T).1.aestronglyMeasurable) ho hc hk
  · rw [Measure.restrict_eq_self _ (subset_refl _)]
    exact ne_top_of_le_ne_top hk.measure_lt_top.ne (measure_mono subset_closure)
  · intro s hs hs' hne
    rw [Measure.restrict_eq_self _ hs]
    exact dls_riemannian_open_pos hs' hne
  · intro x hx
    obtain ⟨a,V,W,hv,hx',hkv,ha,he,hcw,hW⟩ := hl.patch ho hx
    have hne : (U ∩ V).Nonempty := by
      rw [inter_comm]
      exact mem_closure_iff.mp hx _ hv hx'
    exact ⟨V,hv,hx',riemannian_local_estimate Q n hp hm hq hsub a (ho.inter hv) hne
      inter_subset_left hkv ha W he hcw hW⟩

/-- Uniform chart-independent Poincaré estimate over the whole admissible
Sobolev range, for arbitrary common bounds on the orthonormal components. -/
theorem dls_poincare_riemannian (Q n : ℕ) [NeZero Q] [NeZero n]
    (ho : IsOpen U) (hc : IsConnected U) (hk : IsCompact (closure U))
    (hl : IsDLSRiemannianLipschitzDomain m U)
    (hp : 1 ≤ p) (hm : p ≤ ↑(m+1 : ℕ)) (hq : 1 ≤ q)
    (hsub : (p : ℝ)⁻¹ - ((m+1 : ℕ) : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : ∀ x : M, TangentSpace J x ≃ₗᵢ[ℝ] X)
      (f : M → Sym (Source n) Q) (G : Sym (Source n) Q → M → X) (b : Fin (m+1) → M → ℝ),
      DLSFrameGradients F U p f G → DLSFrameBound U p G b →
      ∃ T, MemLp (fun x => matchingDist (f x) T) q ((vol).restrict U) ∧
        (eLpNorm (fun x => matchingDist (f x) T) q ((vol).restrict U)).toReal ≤
          C * (eLpNorm (dlsFrameSize b) p ((vol).restrict U)).toReal := by
  obtain ⟨K,hK,he⟩ := riemannian_global_estimate Q n ho hc hk hl hp hm hq hsub
  refine ⟨K.toReal,ENNReal.toReal_nonneg,fun F f G b hG hb => ?_⟩
  obtain ⟨T,hT⟩ := he ⟨F,f,G,b,hG,hb⟩
  rw [Measure.restrict_restrict_of_subset (subset_refl _)] at hT
  have htop := ENNReal.mul_ne_top hK hb.memLp.eLpNorm_ne_top
  refine ⟨T,hT.trans_lt (lt_top_iff_ne_top.mpr htop),?_⟩
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono htop hT

/-- De Lellis–Spadaro, Propositions 2.12 and 4.9. On an open connected
Lipschitz domain with compact closure, the Lᵖ* distance to a Q-valued center
is controlled by the Lᵖ norm of the intrinsic gradient. The constant is uniform
in the frame and in the map. -/
theorem dls_proposition_4_9 (Q n : ℕ) [NeZero Q] [NeZero n]
    (ho : IsOpen U) (hc : IsConnected U) (hk : IsCompact (closure U))
    (hl : IsDLSRiemannianLipschitzDomain m U)
    (hp : 1 ≤ p) (hm : p < ↑(m+1 : ℕ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : ∀ x : M, TangentSpace J x ≃ₗᵢ[ℝ] X)
      (f : M → Sym (Source n) Q), MemDLSRiemannianSobolev F U p f →
      ∃ G b, DLSFrameGradients F U p f G ∧ DLSLeastFrameBound U p G b ∧
        MemLp (dlsFrameSize b) p ((vol).restrict U) ∧
        ∃ T, MemLp (fun x => matchingDist (f x) T) (dlsSobolevExponent (m+1) p)
          ((vol).restrict U) ∧
        (eLpNorm (fun x => matchingDist (f x) T) (dlsSobolevExponent (m+1) p)
          ((vol).restrict U)).toReal ≤ C * (eLpNorm (dlsFrameSize b) p ((vol).restrict U)).toReal := by
  obtain ⟨hq,hsub⟩ := dlsSobolevExponent_spec hp hm
  obtain ⟨C,hC,he⟩ := dls_poincare_riemannian Q n ho hc hk hl hp hm.le hq hsub.le
  refine ⟨C,hC,fun F f hf => ?_⟩
  obtain ⟨hp',_,G,hG,b,hb⟩ := hf
  obtain ⟨c,hc'⟩ := hb.exists_least hp' hk
  exact ⟨G,c,hG,hc',hc'.1.memLp,he F f G c hG hc'.1⟩

end LeanGeometry.QValued
