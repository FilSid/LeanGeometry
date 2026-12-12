module

public import LeanGeometry.GMT.QValued.DLSPoincareFrame
public import LeanGeometry.GMT.QValued.DLSExtrinsic

/-!
# From frame derivatives to Euclidean Sobolev bounds

In any relatively compact chart patch, coordinate vectors have bounded
length and the chart density is uniformly comparable with Lebesgue measure.
These bounds depend only on the chart and the patch, not on the choice of
frame, the Q-valued map, or its gradient representatives.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Set Metric TopologicalSpace Bundle FiberBundle TauCeti
open scoped NNReal ENNReal Topology Manifold RealInnerProductSpace

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Source m) M]
    [IsManifold 𝓘(ℝ, Source m) 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Source m) x)]
    [IsContinuousRiemannianBundle (Source m) (fun x : M => TangentSpace 𝓘(ℝ, Source m) x)]
local notation "X" => Source m
local notation "J" => 𝓘(ℝ, X)
local notation "vol" => riemannianVolume J M

private theorem chart_pullback_norm {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {g : B → A} {D p : ℝ≥0∞}
    (hD : D ≠ 0) (hd : ν.map g ≤ D • μ) (hg : AEMeasurable g ν)
    {u : A → ℝ} (hu : AEStronglyMeasurable u μ) :
    eLpNorm (u ∘ g) p ν ≤ D ^ (1 / p).toReal * eLpNorm u p μ := by
  have hm := hu.mono_ac (Measure.absolutelyContinuous_of_le_smul hd)
  rw [← eLpNorm_map_measure hm hg,← smul_eq_mul,
    ← eLpNorm_smul_measure_of_ne_zero hD]
  exact eLpNorm_mono_measure _ hd

private theorem scalar_family_size (u : X → ℝ) (hu : ∀ x, 0 ≤ u x) :
    dlsGradientSize (fun _ => u) = Real.sqrt m • u := by
  funext x
  simp only [dlsGradientSize,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Pi.smul_apply,smul_eq_mul]
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (hu x)]

set_option maxHeartbeats 600000 in
/-- On any fixed relatively compact chart domain V, the Lᵠ distance to a
point is controlled by its coordinate version. The coordinate gradient is
controlled in Lᵖ by the intrinsic gradient on the original domain U. -/
theorem dls_riemannian_chart_bounds (a : M) {U V : Set M} (ho : IsOpen V) (hne : V.Nonempty)
    (hs : V ⊆ U) (hk : IsCompact (closure V)) (ha : closure V ⊆ (chartAt X a).source)
    (p q : ℝ≥0∞) :
    let e := chartAt X a
    let W := e '' V
    ∃ A B : ℝ≥0∞, A ≠ ∞ ∧ B ≠ ∞ ∧
      ∀ {n Q : ℕ} (F : ∀ x : M, TangentSpace J x ≃ₗᵢ[ℝ] X) (f : M → Sym (Source n) Q)
        (G : Sym (Source n) Q → M → X) (b : Fin m → M → ℝ),
        DLSFrameGradients F U p f G → DLSFrameBound U p G b →
        (∀ T, eLpNorm (fun x => matchingDist (f x) T) q ((vol).restrict V) ≤
          A * eLpNorm (fun y => matchingDist (f (e.symm y)) T) q (volume.restrict W)) ∧
        ∃ c, IsSobolevBound W p (f ∘ e.symm) c ∧
          eLpNorm (dlsGradientSize c) p (volume.restrict W) ≤
            B * eLpNorm (dlsFrameSize b) p ((vol).restrict U) := by
  intro e W
  let μ := (vol).restrict V
  let ν := volume.restrict W
  have he : V ⊆ e.source := subset_closure.trans ha
  have hwo : IsOpen W := e.isOpen_image_of_subset_source ho he
  have hem : AEMeasurable e.symm ν :=
    (e.continuousOn_symm.mono (e.image_source_eq_target ▸ image_mono he)).aemeasurable
      hwo.measurableSet
  obtain ⟨C,D,hC,hC',hD,hD',hc,hd⟩ := dls_riemannian_volume_comparison volume a ho hne hk ha
  change μ ≤ C • ν.map e.symm at hc
  change ν.map e.symm ≤ D • μ at hd
  have hac := Measure.absolutelyContinuous_of_le_smul hd
  obtain ⟨R,hR,hr⟩ := dls_chartVector_bound a hk ha
  have hmq : C ^ (1 / q).toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hC'
  have hmp : D ^ (1 / p).toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hD'
  refine ⟨_,‖Real.sqrt m‖ₑ * ‖R‖ₑ * D ^ (1 / p).toReal,hmq,by finiteness,?_⟩
  intro n Q F f G b hG hb
  have hmu : μ ≤ (vol).restrict U := Measure.restrict_mono_set _ hs
  have hmem {u : M → ℝ} (hu : MemLp u p ((vol).restrict U)) : MemLp (u ∘ e.symm) p ν := by
    have hm := hu.mono_measure hmu
    exact (chart_pullback_norm hD hd hem hm.aestronglyMeasurable).trans_lt
      (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hmp hm.eLpNorm_ne_top))
  refine ⟨fun T => ?_,?_⟩
  · have hm := ((hG T).1.mono_measure hmu).aestronglyMeasurable.mono_ac hac
    refine (eLpNorm_mono_measure _ hc).trans ?_
    rw [eLpNorm_smul_measure_of_ne_zero hC,eLpNorm_map_measure hm hem]
    exact le_rfl
  let u := dlsFrameSize b ∘ e.symm
  have hu : ∀ y, 0 ≤ R * u y := fun _ => mul_nonneg hR (norm_nonneg _)
  refine ⟨fun _ y => R * u y,⟨fun _ => ⟨(hmem hb.memLp).const_mul R,.of_forall hu⟩,
    fun T => ⟨hmem (hG T).1,fun j => ?_⟩⟩,?_⟩
  · obtain ⟨hm,hpartial⟩ := (hG T).2.2 a V ho hs hk ha j
    refine ⟨_,hm,hpartial,?_⟩
    have he' : ∀ᵐ y ∂ν, ‖G T (e.symm y)‖ ≤ u y :=
      ae_of_ae_map hem (hac.ae_le ((Measure.absolutelyContinuous_of_le hmu).ae_le
        (hb.le_size T)))
    filter_upwards [he',ae_restrict_mem hwo.measurableSet] with y hy hy'
    have hv : e.symm y ∈ V := by
      obtain ⟨x,hx,rfl⟩ := hy'
      rwa [e.left_inv (he hx)]
    apply le_trans (abs_real_inner_le_norm _ _)
    rw [LinearIsometryEquiv.norm_map,mul_comm R]
    exact mul_le_mul hy (hr _ hv j) (norm_nonneg _) (norm_nonneg _)
  · rw [scalar_family_size _ hu,eLpNorm_const_smul]
    change ‖Real.sqrt m‖ₑ * eLpNorm (R • u) p ν ≤ _
    rw [eLpNorm_const_smul,mul_assoc,mul_assoc]
    have ht := chart_pullback_norm (p := p) hD hd hem
      (hb.memLp.mono_measure hmu).aestronglyMeasurable
    exact mul_le_mul_right (mul_le_mul_right
      (ht.trans (mul_le_mul_right (eLpNorm_mono_measure _ hmu) _)) _) _

end LeanGeometry.QValued
