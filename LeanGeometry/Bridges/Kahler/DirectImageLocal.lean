module

public import LeanGeometry.Bridges.Kahler.DirectImage
import LeanGeometry.Bridges.Kahler.DirectImageGluing

/-! # Semipositivity for a holomorphic fiber bundle over an open set

The holomorphic fiber coordinates need exist only locally. The volume
disintegration on each patch determines its continuous density uniquely,
so all the normalized squared frame norms agree on overlaps, even with
different model fibers and choices of linear split. The base can be covered
by arbitrarily many such patches. This result allows nontrivial bundles
but requires local holomorphic triviality.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Set MeasureTheory Function Filter
open scoped ContDiff Manifold ENNReal Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)

variable {d : ℕ} {ι : Type*}

/-- A measure with smooth positive densities of semipositive curvature
on the sets in a cover has a single such density on their union. -/
theorem exists_semipositive_density_of_open_cover (ν : Measure E(d))
    (U : ι → Set V(d)) (D : ι → V(d) → ℝ) (ho : ∀ i, IsOpen (U i))
    (hd : ∀ i, ContDiffOn ℝ ∞ (D i) (U i))
    (hp : ∀ i, ∀ y ∈ U i, 0 < D i y ∧
      ∀ v, 0 ≤ -(localDDC (Real.log ∘ D i) y ![v,I • v]))
    (hμ : let J := (euclideanModelEquiv d).symm
      ∀ i, ν.restrict (J ⁻¹' U i) = (volume.restrict (J ⁻¹' U i)).withDensity
        (fun p ↦ ENNReal.ofReal (D i (J p)))) :
    let J := (euclideanModelEquiv d).symm
    ∃ m : V(d) → ℝ, (∀ i, EqOn m (D i) (U i)) ∧ ContDiffOn ℝ ∞ m (⋃ i, U i) ∧
      (∀ y ∈ ⋃ i, U i, 0 < m y ∧ ∀ v, 0 ≤ -(localDDC (Real.log ∘ m) y ![v,I • v])) ∧
      ν.restrict (J ⁻¹' ⋃ i, U i) = (volume.restrict (J ⁻¹' ⋃ i, U i)).withDensity
        (fun p ↦ ENNReal.ofReal (m (J p))) := by
  intro J
  obtain ⟨M,hM,hmap⟩ := exists_density_of_open_cover (μ := volume) (ν := ν)
    (fun i ↦ J ⁻¹' U i) (fun i ↦ D i ∘ J) (fun i ↦ (ho i).preimage J.continuous)
    (fun i ↦ (hd i).continuousOn.comp J.continuous.continuousOn (fun _ hx ↦ hx))
    (fun i _ hx ↦ (hp i _ hx).1.le) hμ
  let m := M ∘ euclideanModelEquiv d
  have he (i : ι) : EqOn m (D i) (U i) := by
    intro y hy
    have hy' : euclideanModelEquiv d y ∈ J ⁻¹' U i := by
      simpa only [mem_preimage, J, ContinuousLinearEquiv.symm_apply_apply] using hy
    simpa only [m,J,comp_apply,ContinuousLinearEquiv.symm_apply_apply] using hM i hy'
  have hn (i : ι) (y : V(d)) (hy : y ∈ U i) : m =ᶠ[𝓝 y] D i :=
    ((ho i).eventually_mem hy).mono fun _ h ↦ he i h
  refine ⟨m,he,?_,?_,?_⟩
  · intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact (((hd i).contDiffAt ((ho i).mem_nhds hi)).congr_of_eventuallyEq
      (hn i y hi)).contDiffWithinAt
  · intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    rw [he i hi, localDDC_congr ((hn i y hi).fun_comp Real.log)]
    exact hp i y hi
  · rw [preimage_iUnion]
    simpa only [m,J,comp_apply,ContinuousLinearEquiv.apply_symm_apply,comp_def] using hmap

variable {n r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T2Space X] [SigmaCompactSpace X] {w : ↥(closedForms n X)}
    {N : ι → Type*} [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace V(r) (N i)]
    [∀ i, IsManifold I(r) ω (N i)] [∀ i, T2Space (N i)] [∀ i, CompactSpace (N i)]
    [∀ i, ConnectedSpace (N i)] {b : ∀ i, ↥(closedForms r (N i))}

/-- Direct image for a locally holomorphically trivial map with compact
connected Kähler fibers. The total space may have other fibers outside
the covered part of the base. For every positive ambient volume with
semipositive curvature there, the pushforward has a smooth positive
density of semipositive curvature, computed by the local fiber integral
on *each* patch with normalization independent of the volume. -/
theorem exists_directImage_of_locally_trivial (hw : IsPositiveForm w)
    (hb : ∀ i, IsPositiveForm (b i)) (P : ι → V(n) ≃L[ℂ] (V(d) × V(r)))
    (U : ι → Set V(d)) (T : ∀ i, OpenPartialHomeomorph (V(d) × N i) X)
    (hs : ∀ i, (T i).source = U i ×ˢ univ)
    (hT : ∀ i, ContMDiffOn (I(d).prod I(r)) I(n) ω (T i) (T i).source)
    (hR : ∀ i, ContMDiffOn I(n) (I(d).prod I(r)) ω (T i).symm (T i).target)
    (Z : X → V(d)) (hZ : @Measurable X V(d) (borel X) _ Z)
    (ht : ∀ i, (T i).target = Z ⁻¹' U i)
    (hbase : ∀ i, ∀ x ∈ (T i).target, ((T i).symm x).1 = Z x) :
    ∃ C : ι → ℝ, (∀ i, 0 < C i) ∧ ∀ Θ : PositiveVolume n X,
      (∀ (q : Chart n X) z, z ∈ q.val.target → Z (q.val.symm z) ∈ ⋃ i, U i →
        ∀ u, 0 ≤ (ricciVolume Θ).val q z ![u,I • u]) →
      letI : MeasurableSpace X := borel X
      let J := (euclideanModelEquiv d).symm
      ∃ m : V(d) → ℝ, ContDiffOn ℝ ∞ m (⋃ i, U i) ∧
        (∀ y ∈ ⋃ i, U i, 0 < m y ∧ ∀ v, 0 ≤ -(localDDC (Real.log ∘ m) y ![v,I • v])) ∧
        (∀ i, letI : MeasurableSpace (N i) := borel (N i)
          ∀ y (hy : y ∈ U i),
          m y = C i * ((hb i).measureOfVolume (directFiberVolume (P i) (T i) (hT i)
            (hR i) Θ y (fun x ↦ by rw [hs i]; exact ⟨hy,trivial⟩))).real univ) ∧
        ((hw.measureOfVolume Θ).map (euclideanModelEquiv d ∘ Z)).restrict (J ⁻¹' ⋃ i, U i) =
          (volume.restrict (J ⁻¹' ⋃ i, U i)).withDensity (fun p ↦ ENNReal.ofReal (m (J p))) := by
  let : MeasurableSpace X := borel X
  choose C hC hlocal using fun i ↦ exists_directImage_of_trivialization hw (hb i) (P i) (T i)
    (hs i) (hT i) (hR i) Z hZ (hbase i)
  refine ⟨C,hC,fun Θ hn ↦ ?_⟩
  let J := (euclideanModelEquiv d).symm
  have ho (i : ι) : IsOpen (U i) := by
    let x := Classical.arbitrary (N i)
    have he : U i = (fun t ↦ (t,x)) ⁻¹' (T i).source := by
      rw [hs i]
      ext t
      exact ⟨fun h ↦ ⟨h,trivial⟩, fun h ↦ h.1⟩
    rw [he]
    exact (T i).open_source.preimage (continuous_id.prodMk continuous_const)
  choose D hd hp hmap using fun i ↦ hlocal i Θ (fun q z hz hx ↦ hn q z hz
    (mem_iUnion.mpr ⟨i, show q.val.symm z ∈ Z ⁻¹' U i from ht i ▸ hx⟩))
  let ν := (hw.measureOfVolume Θ).map (euclideanModelEquiv d ∘ Z)
  have hμ (i : ι) : ν.restrict (J ⁻¹' U i) = (volume.restrict (J ⁻¹' U i)).withDensity
      (fun p ↦ ENNReal.ofReal (D i (J p))) := by
    have hQ := (euclideanModelEquiv d).continuous.measurable.comp hZ
    have hm := ((ho i).preimage J.continuous).measurableSet
    have he : (euclideanModelEquiv d ∘ Z) ⁻¹' (J ⁻¹' U i) = (T i).target := by
      rw [ht i]
      ext x
      simp only [mem_preimage, comp_apply, J, ContinuousLinearEquiv.symm_apply_apply]
    dsimp only [ν]
    rw [Measure.restrict_map hQ hm, he, ← withDensity_indicator hm]
    exact hmap i
  obtain ⟨m,he,hdm,hpm,hm⟩ := exists_semipositive_density_of_open_cover ν U D ho hd
    (fun i y hy ↦ (hp i y hy).2) hμ
  exact ⟨m,hdm,hpm,fun i y hy ↦ (he i hy).trans (hp i y hy).1,hm⟩

end LeanGeometry.Kahler
