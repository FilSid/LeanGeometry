module

public import LeanGeometry.Bridges.Kahler.ShrinkerMeasurePointwise
public import LeanGeometry.Bridges.Kahler.FiberVarianceOpenFamily
public import LeanGeometry.Bridges.Kahler.FiberVarianceOpenMetric
import LeanGeometry.Bridges.Kahler.FiberVarianceOpenMassFamily

/-! # Metric volume of every fiber on a regular coordinate domain -/

public section
namespace LeanGeometry.Kahler

open KAWA Set Filter Function MeasureTheory IsManifold TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology ENNReal
attribute [local instance] realEuclideanModel_manifold
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X] [T3Space X]
    {w : ↥(closedForms n X)} {φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
    {π : X → Y} {i : Y → V(m)}

/-- On a regular coordinate domain the coefficient of the full horizontal
mixed measure is 2^d times the common volume of every compact connected
fiber. The metric pairs as the ambient restriction on the inclusion, and
the underlying set is the fiber of the original projection. -/
theorem IsKahlerRicciShrinker.exists_fiber_volume_of_regular_mixed_measure
    (hs : IsKahlerRicciShrinker w φ a) (hπ : IsProperMap π) (honto : Surjective π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (hC : ∀ y ∈ regularValues n d π i, IsPreconnected (π ⁻¹' {y}))
    (g : OpenPartialHomeomorph Y V(d)) (B : Opens E(d)) (U : Opens X)
    [Nonempty U] [SigmaCompactSpace U]
    (hB : ∀ y ∈ B, let v := (euclideanModelEquiv d).symm y
      v ∈ g.target ∧ g.symm v ∈ regularValues n d π i ∧ IsEmbeddedChartAt i g (g.symm v))
    (hU : ∀ x, x ∈ U ↔ π x ∈ g.source ∧ euclideanModelEquiv d (g (π x)) ∈ B)
    (T : Finset (Fin n)) (hT : T.card = d)
    (hu : ∀ (j : Chart n U) z, z ∈ j.val.target →
      ContDiffAt ℂ ω ((fun x : U ↦ g (π x.val)) ∘ j.val.symm) z)
    {c : ℝ} (hc : 0 < c)
    (hmix : letI : MeasurableSpace U := borel U
      let u := fun x : U ↦ g (π x.val)
      let W := restrictClosed w U
      let Q := ∑ j, ddC n U (smoothProjectionSq u hu j)
      let μ₀ := riemannianVolumeMeasure (I := realEuclideanModel n) (M := U)
        (realMetricOfPositive W (positive_restrictClosed hs.positive U))
      (μ₀.withDensity (fun x ↦ ENNReal.ofReal (horizontalMixedDensity W Q W T x))).map
        (euclideanModelEquiv d ∘ u) = ENNReal.ofReal c • volume.restrict (B : Set E(d))) :
    ∃ V_F : ℝ, 0 < V_F ∧ c = 2 ^ d * V_F ∧ ∀ y ∈ B,
      let v := (euclideanModelEquiv d).symm y
      let F := {x : U // g (π x.val) = v}
      Set.range (fun x : F ↦ x.val.val) = π ⁻¹' {g.symm v} ∧
      ∃ (atlas : ChartedSpace V(n - d) F) (hK : CompactSpace F), letI := atlas
        letI := hK
        ∃ hF : IsManifold I(n - d) ω F, letI := hF
          ConnectedSpace F ∧ ∃ (b : ↥(closedForms (n - d) F)) (hb : IsPositiveForm b),
            (∀ (e : Chart (n - d) F) (j : Chart n U) t,
              t ∈ e.val.target → (e.val.symm t).val ∈ j.val.source →
              ContDiffAt ℂ ω (fun z ↦ j.val (e.val.symm z).val) t ∧
              Injective (fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t) ∧
              ∀ u s, b.val e t ![u,s] =
                (restrictClosed w U).val j (j.val (e.val.symm t).val)
                  ![fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t u,
                    fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t s]) ∧
            (hb.measureOfVolume hb.volume) univ = ENNReal.ofReal V_F := by
  let hw := positive_restrictClosed hs.positive U
  let q := fun x : U ↦ g (π x.val)
  let F := fun y : E(d) ↦ {x : U // q x = (euclideanModelEquiv d).symm y}
  have hproper : ∀ K : Set E(d), IsCompact K → K ⊆ B →
      IsCompact ((euclideanModelEquiv d ∘ q) ⁻¹' K) := by
    obtain ⟨U', hU', hlocal⟩ := regular_open_preimage hπ hh g B hB
    have he : U' = U := by
      ext x
      exact (hU' x).trans (hU x).symm
    subst U'
    exact hlocal.2.1
  obtain ⟨-, -, P, z, chart, A, hz, hf⟩ :=
    exists_regular_open_fiber_family hπ hh hC g B U hB hU hw.volume
  let : MeasurableSpace U := borel U
  let : ∀ y, ChartedSpace V(n - d) (F y) := chart
  let : ∀ y, IsManifold I(n - d) ω (F y) := fun y ↦ (hf y).1
  let : ∀ y, CompactSpace (F y) := fun y ↦ (hf y).2.1
  let : ∀ y, SigmaCompactSpace (F y) := fun _ ↦ inferInstance
  have hA (y : E(d)) : ∀ e, IsFiberSlice q ((euclideanModelEquiv d).symm y) P (A y e) e.val :=
    (hf y).2.2.2.2.2
  let b := fun y ↦ fiberMetric hw.volume (A y) (hA y) (primitiveOn U φ) a
  have hb (y : E(d)) : IsPositiveForm (b y) := hs.openFiberMetric_positive U (A y) (hA y)
  have hpull (y : E(d)) (e : Chart (n - d) (F y)) (j : Chart n U) (t)
      (ht : t ∈ e.val.target) (hj : (e.val.symm t).val ∈ j.val.source) (u s) :
      (b y).val e t ![u,s] = (restrictClosed w U).val j (j.val (e.val.symm t).val)
        ![fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t u,
          fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t s] :=
    fiberMetric_apply hw.volume (A y) (hA y) (primitiveOn U φ) hs.scale_pos.ne'
      (restrictClosed w U) (hs.restrict_form_equation U) e j ht hj u s
  have hd : d ≤ n := hT ▸ T.card_le_univ.trans_eq (Fintype.card_fin n)
  let σ : Fin n ≃ Fin d ⊕ Fin (n - d) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_sum, Nat.add_sub_of_le hd])
  have hvol := hw.fiber_volume_of_horizontal_mixed σ T hT P q hu A hA b hb hpull z hz
    (B : Set _) B.isOpen hproper c (by
      dsimp only
      rw [hw.measureOfVolume_volume]
      exact hmix)
  have ht : 0 < (2 : ℝ) ^ d := pow_pos zero_lt_two _
  refine ⟨c / 2 ^ d, div_pos hc ht, (mul_div_cancel₀ _ ht.ne').symm, ?_⟩
  intro y hy v
  have hv : v ∈ g.target := (hB y hy).1
  constructor
  · ext x
    constructor
    · rintro ⟨x,rfl⟩
      have hsrc := ((hU x.val.val).mp x.val.property).1
      change π x.val.val = g.symm v
      exact (g.left_inv hsrc).symm.trans (congrArg g.symm x.property)
    · intro hx
      change π x = g.symm v at hx
      have hsrc : π x ∈ g.source := hx ▸ g.map_target hv
      have hval : g (π x) = v := by rw [hx, g.right_inv hv]
      have hmem : x ∈ U := (hU x).mpr ⟨hsrc, by
        rw [hval, show v = (euclideanModelEquiv d).symm y from rfl,
          (euclideanModelEquiv d).apply_symm_apply]
        exact hy⟩
      exact ⟨⟨⟨x,hmem⟩,hval⟩,rfl⟩
  · have hne : Nonempty (F y) :=
      (nonempty_regular_open_fiber_iff honto g B U (fun t ht ↦ (hB t ht).1) hU y).mpr hy
    have hpre : PreconnectedSpace (F y) := (hf y).2.2.1
    have hcF : ConnectedSpace (F y) := { toPreconnectedSpace := hpre, toNonempty := hne }
    refine ⟨chart y, (hf y).2.1, (hf y).1, hcF, b y, hb y, ?_, ?_⟩
    · intro e j t ht hj
      have hh' := fiber_inclusion_chart (A y e) e.val (hA y e) j ht hj
      exact ⟨hh'.1, hh'.2, hpull y e j t ht hj⟩
    apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top).mp
    rw [← hvol y hy, ← ENNReal.ofReal_mul ht.le, mul_div_cancel₀ _ ht.ne']

end LeanGeometry.Kahler
