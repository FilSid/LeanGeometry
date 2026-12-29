module

public import LeanGeometry.Bridges.Kahler.DirectImageLocal
public import LeanGeometry.Geometry.Kahler.ChartRepresentative

/-! # Direct image on a coordinate domain of the base

The pushforward is first restricted to the chart source, then expressed
in Euclidean coordinates. This order allows arbitrary behavior of the
map outside that part of the base. Only whole fibers above the local
patches enter the direct image formula.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Set MeasureTheory Function Filter
open scoped ContDiff Manifold ENNReal Topology

section

variable {X Y A : Type*} [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]

/-- In any chart, restricting the coordinate pushforward to a patch is
equivalent to first restricting the ambient measure to its full preimage.
An arbitrary measurable extension of the coordinate map may be used. -/
theorem restrict_map_chart (μ : Measure X) (a : OpenPartialHomeomorph Y A)
    {Z : X → Y} (hZ : Measurable Z) {F : X → A} (hF : Measurable F)
    (he : ∀ x, Z x ∈ a.source → F x = a (Z x)) {U : Set A} (hU : MeasurableSet U) :
    (((μ.map Z).restrict a.source).map a).restrict U =
      (μ.restrict (Z ⁻¹' (a.source ∩ a ⁻¹' U))).map F := by
  have ha := a.continuousOn.aemeasurable (μ := μ.map Z) a.open_source.measurableSet
  rw [Measure.restrict_map hZ a.open_source.measurableSet] at ha ⊢
  rw [ha.map_map_of_aemeasurable hZ.aemeasurable]
  have heq : a ∘ Z =ᵐ[μ.restrict (Z ⁻¹' a.source)] F :=
    (ae_restrict_mem (hZ a.open_source.measurableSet)).mono fun x hx ↦ (he x hx).symm
  rw [Measure.map_congr heq,Measure.restrict_map hF hU,Measure.restrict_restrict (hF hU)]
  have hs : F ⁻¹' U ∩ Z ⁻¹' a.source = Z ⁻¹' (a.source ∩ a ⁻¹' U) := by
    ext x
    change (F x ∈ U ∧ Z x ∈ a.source) ↔ (Z x ∈ a.source ∧ a (Z x) ∈ U)
    constructor
    · rintro ⟨hx,hy⟩
      exact ⟨hy,he x hy ▸ hx⟩
    · rintro ⟨hx,hy⟩
      exact ⟨by rwa [he x hx],hx⟩
  rw [hs]

end

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)

variable {n d r : ℕ} {X Y ι : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T2Space X] [SigmaCompactSpace X] {w : ↥(closedForms n X)}
    [TopologicalSpace Y] [ChartedSpace V(d) Y]
    {N : ι → Type*} [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace V(r) (N i)]
    [∀ i, IsManifold I(r) ω (N i)] [∀ i, T2Space (N i)] [∀ i, CompactSpace (N i)]
    [∀ i, ConnectedSpace (N i)] {b : ∀ i, ↥(closedForms r (N i))}

/-- The direct image in one base chart, with an arbitrary open cover by
holomorphic trivializations. Curvature is required only above this chart,
and no compatibility with the base complex structure outside it is needed. -/
theorem exists_directImage_of_chart (hw : IsPositiveForm w)
    (Z : X → Y) (hZ : @Measurable X Y (borel X) (borel Y) Z) (e : Chart d Y)
    (hb : ∀ i, IsPositiveForm (b i)) (P : ι → V(n) ≃L[ℂ] (V(d) × V(r)))
    (U : ι → Set V(d)) (hcover : ⋃ i, U i = e.val.target)
    (T : ∀ i, OpenPartialHomeomorph (V(d) × N i) X)
    (hs : ∀ i, (T i).source = U i ×ˢ univ)
    (hT : ∀ i, ContMDiffOn (I(d).prod I(r)) I(n) ω (T i) (T i).source)
    (hR : ∀ i, ContMDiffOn I(n) (I(d).prod I(r)) ω (T i).symm (T i).target)
    (ht : ∀ i, (T i).target = Z ⁻¹' (e.val.source ∩ e.val ⁻¹' U i))
    (hbase : ∀ i, ∀ x ∈ (T i).target, ((T i).symm x).1 = e.val (Z x)) :
    ∃ C : ι → ℝ, (∀ i, 0 < C i) ∧ ∀ Θ : PositiveVolume n X,
      (∀ (q : Chart n X) z, z ∈ q.val.target → Z (q.val.symm z) ∈ e.val.source →
        ∀ u, 0 ≤ (ricciVolume Θ).val q z ![u,I • u]) →
      letI : MeasurableSpace X := borel X
      letI : MeasurableSpace Y := borel Y
      let a := euclideanChart e
      ∃ m : V(d) → ℝ, ContDiffOn ℝ ∞ m e.val.target ∧
        (∀ y ∈ e.val.target, 0 < m y ∧ ∀ v, 0 ≤ -(localDDC (Real.log ∘ m) y ![v,I • v])) ∧
        (∀ i, letI : MeasurableSpace (N i) := borel (N i)
          ∀ y (hy : y ∈ U i),
          m y = C i * ((hb i).measureOfVolume (directFiberVolume (P i) (T i) (hT i)
            (hR i) Θ y (fun x ↦ by rw [hs i]; exact ⟨hy,trivial⟩))).real univ) ∧
        (((hw.measureOfVolume Θ).map Z).restrict a.source).map a =
          (volume.restrict a.target).withDensity
            (fun p ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm p))) := by
  classical
  let : MeasurableSpace X := borel X
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let a := euclideanChart e
  let J := (euclideanModelEquiv d).symm
  let F := e.val.source.indicator e.val ∘ Z
  have hF : Measurable F :=
    (e.val.continuousOn.measurable_piecewise (g := fun _ ↦ 0) continuousOn_const
      e.val.open_source.measurableSet).comp hZ
  have he (x : X) (hx : Z x ∈ e.val.source) : F x = e.val (Z x) := indicator_of_mem hx _
  have hsrc (i : ι) (x : X) (hx : x ∈ (T i).target) : Z x ∈ e.val.source :=
    (show x ∈ Z ⁻¹' (e.val.source ∩ e.val ⁻¹' U i) from ht i ▸ hx).1
  choose C hC hlocal using fun i ↦ exists_directImage_of_trivialization hw (hb i) (P i) (T i)
    (hs i) (hT i) (hR i) F hF (fun x hx ↦ (hbase i x hx).trans (he x (hsrc i x hx)).symm)
  refine ⟨C,hC,fun Θ hn ↦ ?_⟩
  have ho (i : ι) : IsOpen (U i) := by
    let x := Classical.arbitrary (N i)
    have h : U i = (fun t ↦ (t,x)) ⁻¹' (T i).source := by
      rw [hs i]
      ext t
      exact ⟨fun h ↦ ⟨h,trivial⟩, fun h ↦ h.1⟩
    rw [h]
    exact (T i).open_source.preimage (continuous_id.prodMk continuous_const)
  choose D hd hp hmap using fun i ↦ hlocal i Θ (fun q z hz hx ↦ hn q z hz (hsrc i _ hx))
  let μ := (hw.measureOfVolume Θ).map Z
  let ν := (μ.restrict a.source).map a
  have hμ (i : ι) : ν.restrict (J ⁻¹' U i) = (volume.restrict (J ⁻¹' U i)).withDensity
      (fun p ↦ ENNReal.ofReal (D i (J p))) := by
    have hm := ((ho i).preimage J.continuous).measurableSet
    have hQ := (euclideanModelEquiv d).continuous.measurable.comp hF
    have hpre : a ⁻¹' (J ⁻¹' U i) = e.val ⁻¹' U i := by
      ext y
      change J (euclideanModelEquiv d (e.val y)) ∈ U i ↔ _
      rw [ContinuousLinearEquiv.symm_apply_apply]
      rfl
    have h := restrict_map_chart (hw.measureOfVolume Θ) a hZ hQ
      (fun x hx ↦ congrArg (euclideanModelEquiv d) (he x hx)) hm
    rw [hpre,show a.source = e.val.source from rfl, ← ht i, hmap i,withDensity_indicator hm] at h
    exact h
  obtain ⟨m,hmd,hdm,hpm,hm⟩ := exists_semipositive_density_of_open_cover ν U D ho hd
    (fun i y hy ↦ (hp i y hy).2) hμ
  rw [hcover] at hdm hpm hm
  have hν : ∀ᵐ p ∂ν, p ∈ a.target :=
    (ae_map_iff (a.continuousOn.aemeasurable a.open_source.measurableSet)
      a.open_target.measurableSet).mpr
      ((ae_restrict_mem a.open_source.measurableSet).mono fun _ h ↦ a.map_source h)
  exact ⟨m,hdm,hpm,fun i y hy ↦ (hmd i hy).trans (hp i y hy).1,
    (Measure.restrict_eq_self_of_ae_mem hν).symm.trans hm⟩

end LeanGeometry.Kahler
