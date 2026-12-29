module

public import LeanGeometry.Bridges.Kahler.DirectImageBase
public import LeanGeometry.Bridges.Kahler.DirectImageVolume

/-! # Anticanonical direct image on a complex manifold

For a locally holomorphically trivial map with compact connected Kähler
fibers, the actual pushforward of any smooth positive volume of semipositive
curvature defines a smooth positive volume on the base, with semipositive
Ricci form. The Euclidean coefficient is the normalized squared norm of the
relative frame in every local trivialization. Both the fiber models and the
linear coordinate splittings may vary across the cover.

The base needs no reference metric. When one is given, its measure of this
volume is exactly the pushforward. Local triviality is used for the fixed
complex fiber in the variance argument.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Set MeasureTheory Function Filter
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n d r : ℕ}
    {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T2Space X] [SigmaCompactSpace X] {w : ↥(closedForms n X)}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace V(d) Y] [IsManifold I(d) ω Y]
    {ι : Chart d Y → Type*} {N : ∀ e, ι e → Type*}
    [∀ e i, TopologicalSpace (N e i)] [∀ e i, ChartedSpace V(r) (N e i)]
    [∀ e i, IsManifold I(r) ω (N e i)] [∀ e i, T2Space (N e i)] [∀ e i, CompactSpace (N e i)]
    [∀ e i, ConnectedSpace (N e i)] {b : ∀ e i, ↥(closedForms r (N e i))}

/-- Rank-one anticanonical direct image with local holomorphic fiber
coordinates. This gives a volume on the base itself, its Ricci inequality
in every direction and its local fiber-integral formula. -/
theorem exists_directImage_of_holomorphic_bundle (hw : IsPositiveForm w) (Z : X → Y)
    (hb : ∀ e i, IsPositiveForm (b e i))
    (P : ∀ e, ι e → V(n) ≃L[ℂ] (V(d) × V(r)))
    (U : ∀ e, ι e → Set V(d)) (hcover : ∀ e, ⋃ i, U e i = e.val.target)
    (T : ∀ e i, OpenPartialHomeomorph (V(d) × N e i) X)
    (hs : ∀ e i, (T e i).source = U e i ×ˢ univ)
    (hT : ∀ e i, ContMDiffOn (I(d).prod I(r)) I(n) ω (T e i) (T e i).source)
    (hR : ∀ e i, ContMDiffOn I(n) (I(d).prod I(r)) ω (T e i).symm (T e i).target)
    (ht : ∀ e i, (T e i).target = Z ⁻¹' (e.val.source ∩ e.val ⁻¹' U e i))
    (hbase : ∀ e i, ∀ x ∈ (T e i).target, ((T e i).symm x).1 = e.val (Z x)) :
    ∃ C : ∀ e, ι e → ℝ, (∀ e i, 0 < C e i) ∧ ∀ Θ : PositiveVolume n X,
      (∀ (q : Chart n X) z, z ∈ q.val.target → ∀ u, 0 ≤ (ricciVolume Θ).val q z ![u,I • u]) →
      letI : MeasurableSpace X := borel X
      letI : MeasurableSpace Y := borel Y
      let ν := (hw.measureOfVolume Θ).map Z
      ∃ Ω : PositiveVolume d Y,
        (∀ e, ∀ z ∈ e.val.target, ∀ v, 0 ≤ (ricciVolume Ω).val e z ![v,I • v]) ∧
        (∀ (e : Chart d Y), let a := euclideanChart e
          (ν.restrict a.source).map a = (volume.restrict a.target).withDensity
            (fun q ↦ ENNReal.ofReal (2 ^ d * Ω.density e ((euclideanModelEquiv d).symm q)))) ∧
        (∀ e i, letI : MeasurableSpace (N e i) := borel (N e i)
          ∀ z (hz : z ∈ U e i), 2 ^ d * Ω.density e z =
            C e i * ((hb e i).measureOfVolume (directFiberVolume (P e i) (T e i) (hT e i)
              (hR e i) Θ z (fun x ↦ by rw [hs e i]; exact ⟨hz,trivial⟩))).real univ) ∧
        (∀ [T2Space Y] [SigmaCompactSpace Y] {β : ↥(closedForms d Y)} (hβ : IsPositiveForm β),
          hβ.measureOfVolume Ω = ν) := by
  let : MeasurableSpace X := borel X
  let : MeasurableSpace Y := borel Y
  let : BorelSpace X := ⟨rfl⟩
  let : BorelSpace Y := ⟨rfl⟩
  have hc : Continuous Z := by
    rw [continuous_iff_continuousAt]
    intro x
    let e := achart V(d) (Z x)
    have hx : Z x ∈ e.val.source := mem_chart_source _ _
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show e.val (Z x) ∈ ⋃ i, U e i from
      (hcover e).symm ▸ e.val.map_source hx)
    have h : x ∈ (T e i).target := by
      rw [ht e i]
      exact ⟨hx,hi⟩
    have hp : ((T e i).symm x).1 ∈ e.val.target := by
      rw [hbase e i x h]
      exact e.val.map_source hx
    apply ((e.val.continuousAt_symm hp).comp (x := x)
      (f := fun p ↦ ((T e i).symm p).1) ((T e i).continuousAt_symm h).fst).congr
    filter_upwards [(T e i).open_target.eventually_mem h] with p hp'
    change e.val.symm ((T e i).symm p).1 = Z p
    rw [hbase e i p hp']
    exact e.val.left_inv (show p ∈ Z ⁻¹' (e.val.source ∩ e.val ⁻¹' U e i) from ht e i ▸ hp').1
  choose C hC hlocal using fun e ↦ exists_directImage_of_chart hw Z hc.measurable e
    (hb e) (P e) (U e) (hcover e) (T e) (hs e) (hT e) (hR e) (ht e) (hbase e)
  refine ⟨C,hC,fun Θ hn ↦ ?_⟩
  let ν := (hw.measureOfVolume Θ).map Z
  choose m hd hp hmass hmap using fun e ↦ hlocal e Θ (fun q z hz _ ↦ hn q z hz)
  obtain ⟨Ω,hΩ⟩ := exists_positiveVolume_of_chart_densities ν m hmap hd
    (fun e z hz ↦ (hp e z hz).1)
  have hμ (e : Chart d Y) :
      let a := euclideanChart e
      (ν.restrict a.source).map a = (volume.restrict a.target).withDensity
        (fun q ↦ ENNReal.ofReal (2 ^ d * Ω.density e ((euclideanModelEquiv d).symm q))) := by
    refine (hmap e).trans ?_
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (euclideanChart e).open_target.measurableSet] with q hq
    exact congrArg ENNReal.ofReal (hΩ e _ hq).1
  refine ⟨Ω,?_,hμ,?_,?_⟩
  · intro e z hz v
    rw [(hΩ e z hz).2]
    exact (hp e z hz).2 v
  · intro e i z hz
    have ht' : z ∈ e.val.target := by rw [← hcover e]; exact mem_iUnion.mpr ⟨i,hz⟩
    exact (hΩ e z ht').1.symm.trans (hmass e i z hz)
  · intro _ _ β hβ
    exact measureOfVolume_eq_of_chart_densities hβ ν Ω hμ

end LeanGeometry.Kahler
