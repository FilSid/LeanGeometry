module

public import LeanGeometry.Bridges.Kahler.DirectFamilyIntegral
public import LeanGeometry.Geometry.Kahler.DirectFamilyTranslation
import LeanGeometry.Bridges.Kahler.FiberVarianceStokes

/-! # Direct-image volume from holomorphic translations

The real-valued density of the pushforward is the total mass of the
vertical density up to a single positive normalization factor. In the
translation case the model fiber is the actual zero fiber. The result
uses no isometry assumption on the translations.
-/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory Function Set
open scoped ContDiff Manifold ENNReal

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
local notation "N(" Z ")" => {x // Z x = 0}
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)} (hw : IsPositiveForm w)

/-- The mass density formula for a holomorphically trivial family with
compact model fiber. The positive constant depends only on the splitting
and works simultaneously for all smooth positive ambient volumes. -/
theorem exists_directFamily_of_compact_trivialization
    {N : Type*} [TopologicalSpace N] [ChartedSpace V(r) N] [IsManifold I(r) ω N]
    [T2Space N] [CompactSpace N] {b : ↥(closedForms r N)} (hb : IsPositiveForm b)
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (T : V(d) × N ≃ₜ X)
    (hT : ContMDiff (I(d).prod I(r)) I(n) ω T)
    (hR : ContMDiff I(n) (I(d).prod I(r)) ω T.symm)
    (Z : X → V(d)) (hbase : ∀ y x, Z (T (y,x)) = y) :
    ∃ C : ℝ, 0 < C ∧ ∀ Θ : PositiveVolume n X, ∃ Ω : V(d) → PositiveVolume r N,
      (∀ y (e : Chart r N) (v : V(r)), v ∈ e.val.target →
        ∀ q : Chart n X, T (y,e.val.symm v) ∈ q.val.source →
          let F := fun p : V(d) × V(r) ↦ q.val (T (p.1,e.val.symm p.2))
          ContDiffAt ℂ ω F (y,v) ∧
            (Ω y).density e v =
              Complex.normSq (fderiv ℂ (F ∘ P) (P.symm (y,v))).toLinearMap.det *
                Θ.density q (F (y,v))) ∧
      letI : MeasurableSpace X := borel X
      letI : MeasurableSpace N := borel N
      (hw.measureOfVolume Θ).map (euclideanModelEquiv d ∘ Z) =
        (volume : Measure E(d)).withDensity (fun y ↦ ENNReal.ofReal
          (C * (hb.measureOfVolume (Ω ((euclideanModelEquiv d).symm y))).real univ)) := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  obtain ⟨k,hk,hmap⟩ := euclideanSplit_map_volume P
  let C := k * 2 ^ n / 2 ^ r
  have hC : 0 < C := div_pos (mul_pos hk (pow_pos zero_lt_two n)) (pow_pos zero_lt_two r)
  refine ⟨C,hC,fun Θ ↦ ?_⟩
  let t := T.toOpenPartialHomeomorph
  have hs : t.source = (univ : Set V(d)) ×ˢ univ := by
    rw [Homeomorph.toOpenPartialHomeomorph_source, univ_prod_univ]
  have hz (x : X) : (T.symm x).1 = Z x := by
    have h := hbase (T.symm x).1 (T.symm x).2
    rw [Prod.mk.eta,T.apply_symm_apply] at h
    exact h.symm
  have hZ : Measurable Z := (T.symm.continuous.fst.congr hz).measurable
  obtain ⟨Ω,hd,hm⟩ := exists_directFamily_of_trivialization P t hs hT.contMDiffOn hR.contMDiffOn
    Θ hb hw Z hZ (fun x _ ↦ hz x) hk hmap
  refine ⟨Ω,fun y ↦ hd y (mem_univ y),?_⟩
  have h := (hm 1 measurable_const).2
  rw [withDensity_one, show t.target = univ from rfl, Measure.restrict_univ,
    preimage_univ, indicator_univ] at h
  rw [h]
  apply congrArg (Measure.withDensity (volume : Measure E(d)))
  funext y
  let μ := hb.measureOfVolume (Ω ((euclideanModelEquiv d).symm y))
  let : IsFiniteMeasure μ := hb.measureOfVolume_finite _
  change ENNReal.ofReal C * (∫⁻ _ : N, 1 ∂μ) = ENNReal.ofReal (C * μ.real univ)
  rw [lintegral_one, ENNReal.ofReal_mul hC.le, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- In the coordinates supplied by a holomorphic translation family,
the Jacobian formula and the pushforward measure refer to the same
trivialization and the same family of positive volumes. The reference
form on the zero fiber need only be positive. -/
theorem exists_directFamily_of_translations
    (Z : X → V(d)) (hZ : ContMDiff I(n) I(d) ω Z)
    [ChartedSpace V(r) N(Z)] [IsManifold I(r) ω N(Z)] [CompactSpace N(Z)]
    {P : V(n) ≃L[ℂ] (V(d) × V(r))}
    (Q : Chart r N(Z) → OpenPartialHomeomorph X V(n))
    (hQ : ∀ e, IsFiberSlice Z 0 P (Q e) e.val)
    {b : ↥(closedForms r N(Z))} (hb : IsPositiveForm b)
    (A B : V(d) → X → X) (hcA : Continuous (uncurry A)) (hcB : Continuous (uncurry B))
    (hAB : ∀ y x, A y (B y x) = x) (hBA : ∀ y x, B y (A y x) = x)
    (hZA : ∀ y x, Z (A y x) = Z x + y) (hZB : ∀ y x, Z (B y x) = Z x - y)
    (ha : ∀ y (e q : Chart n X) z, z ∈ e.val.target → A y (e.val.symm z) ∈ q.val.source →
      ContDiffAt ℂ ω (fun p : V(d) × V(n) ↦ q.val (A p.1 (e.val.symm p.2))) (y,z))
    (hb' : ∀ y (e q : Chart n X) z, z ∈ e.val.target → B y (e.val.symm z) ∈ q.val.source →
      ContDiffAt ℂ ω (fun p : V(d) × V(n) ↦ q.val (B p.1 (e.val.symm p.2))) (y,z)) :
    ∃ T : V(d) × N(Z) ≃ₜ X, (∀ y x, Z (T (y,x)) = y) ∧ (∀ y x, T (y,x) = A y x.val) ∧
      ∃ Ω : V(d) → PositiveVolume r N(Z),
        (∀ y (e : Chart r N(Z)) (v : V(r)), v ∈ e.val.target →
          ∀ q : Chart n X, T (y,e.val.symm v) ∈ q.val.source →
            let F := fun p : V(d) × V(r) ↦ q.val (T (p.1,e.val.symm p.2))
            ContDiffAt ℂ ω F (y,v) ∧
              (Ω y).density e v =
                Complex.normSq (fderiv ℂ (F ∘ P) (P.symm (y,v))).toLinearMap.det *
                  hw.volume.density q (F (y,v))) ∧
        ∃ C : ℝ, 0 < C ∧
          letI : MeasurableSpace X := borel X
          letI : MeasurableSpace N(Z) := borel N(Z)
          (hw.measureOfVolume hw.volume).map (euclideanModelEquiv d ∘ Z) =
            (volume : Measure E(d)).withDensity (fun y ↦ ENNReal.ofReal
              (C * (hb.measureOfVolume (Ω ((euclideanModelEquiv d).symm y))).real univ)) := by
  obtain ⟨T,ht,hz,_,hT,hR⟩ :=
    exists_trivialization_of_translations Z hZ Q hQ A B hcA hcB hAB hBA hZA hZB ha hb'
  obtain ⟨C,hC,hfam⟩ := exists_directFamily_of_compact_trivialization hw hb P T hT hR Z hz
  obtain ⟨Ω,hd,hm⟩ := hfam hw.volume
  exact ⟨T,hz,ht,Ω,hd,C,hC,hm⟩

end LeanGeometry.Kahler
