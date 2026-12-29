module

public import LeanGeometry.Bridges.Kahler.DirectImageBundle
public import LeanGeometry.Bridges.Kahler.AnticanonicalImageMass
public import LeanGeometry.Geometry.Kahler.DirectImageLine

/-! # The intrinsic L² metric and semipositivity of the rank-one direct image

For a holomorphic fiber bundle the anticanonical line of the base is
identified locally with the space of holomorphic sections of the fiber
canonical line tensored with the ambient anticanonical line. The choice
of linear split contributes a constant on each patch. Normalizing the
tensor frame by this constant gives the *same* intrinsic L² norm on the
base in every patch. It is the metric of the actual pushforward volume
and has semipositive curvature in every direction.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Set MeasureTheory IsManifold Module
open scoped ContDiff Manifold TensorProduct

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n d r : ℕ}
    {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X] [IsManifold I(n) ω X]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace V(d) Y] [IsManifold I(d) ω Y]

private theorem normalized_fiber {N : Type*} [TopologicalSpace N] [ChartedSpace V(r) N]
    [IsManifold I(r) ω N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    {b : ↥(closedForms r N)} (hb : IsPositiveForm b)
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (T : OpenPartialHomeomorph (V(d) × N) X)
    (hT : ContMDiffOn (I(d).prod I(r)) I(n) ω T T.source)
    (hR : ContMDiffOn I(n) (I(d).prod I(r)) ω T.symm T.target)
    (e : Chart d Y) (z : V(d)) (hz : z ∈ e.val.target)
    (ht : ∀ p, (z,p) ∈ T.source) {κ : ℝ} (hκ : 0 < κ) :
    ∃ E : Dual ℂ (CanonicalLine d Y (e.val.symm z)) ≃ₗ[ℂ]
        ↥(anticanonicalImage (fun p ↦ T (z,p))),
      (∀ β (f : Chart r N) p, p ∈ f.val.source →
        (E β).val p = ((κ : ℂ) * β (canonicalFrame e.val (e.val.symm z))) •
          (canonicalFrame f.val p ⊗ₜ[ℂ] anticanonicalFrame (directFamilyChart P T f) (T (z,p)))) ∧
      ∀ (Θ : PositiveVolume n X) (Γ : PositiveVolume r N) β,
        letI : MeasurableSpace N := borel N
        let H := fun p ↦ anticanonicalNormSq Θ Γ p (T (z,p)) ((E β).val p)
        Integrable H (hb.measureOfVolume Γ) ∧
          (∫ p, H p ∂hb.measureOfVolume Γ) =
            normSq (β (canonicalFrame e.val (e.val.symm z))) *
              (κ ^ 2 * (hb.measureOfVolume (directFiberVolume P T hT hR Θ z ht)).real univ) := by
  obtain ⟨L,hL,hint⟩ := exists_anticanonicalImage_integral_of_trivialization hb P T hT hR z ht
  let A := anticanonicalCoordinates (subset_maximalAtlas (I := I(d)) (n := ω) e.property)
    (e.val.map_target hz)
  let K := LinearEquiv.smulOfNeZero ℂ ℂ (κ : ℂ) (ofReal_ne_zero.mpr hκ.ne')
  let E := A.trans (K.trans L)
  have he (β : Dual ℂ (CanonicalLine d Y (e.val.symm z))) :
      E β = L ((κ : ℂ) * β (canonicalFrame e.val (e.val.symm z))) := by
    dsimp only [E,K,A]
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.smulOfNeZero_apply,
      anticanonicalCoordinates_apply,smul_eq_mul]
  refine ⟨E,fun β f p hp ↦ ?_,fun Θ Γ β ↦ ?_⟩
  · rw [he]
    exact hL _ f p hp
  · let : MeasurableSpace N := borel N
    obtain ⟨_,hi,hm⟩ := hint ((κ : ℂ) * β (canonicalFrame e.val (e.val.symm z))) Θ Γ
    rw [he]
    refine ⟨hi,hm.trans ?_⟩
    rw [map_mul,normSq_ofReal,sq]
    ac_rfl

variable [T2Space X] [SigmaCompactSpace X] {w : ↥(closedForms n X)}
    {ι : Chart d Y → Type*} {N : ∀ e, ι e → Type*}
    [∀ e i, TopologicalSpace (N e i)] [∀ e i, ChartedSpace V(r) (N e i)]
    [∀ e i, IsManifold I(r) ω (N e i)] [∀ e i, T2Space (N e i)] [∀ e i, CompactSpace (N e i)]
    [∀ e i, ConnectedSpace (N e i)] {b : ∀ e i, ↥(closedForms r (N e i))}

/-- The anticanonical direct image with normalized frame, intrinsic L²
metric, pushforward formula and semipositive Ricci form. For every base
multivector the squared norm is computed on *every* patch, with any
positive volume on the model fiber. All the identifications are fixed
before the ambient and fiber volumes are chosen. -/
theorem exists_anticanonicalImage_of_holomorphic_bundle (hw : IsPositiveForm w) (Z : X → Y)
    (hb : ∀ e i, IsPositiveForm (b e i))
    (P : ∀ e, ι e → V(n) ≃L[ℂ] (V(d) × V(r)))
    (U : ∀ e, ι e → Set V(d)) (hcover : ∀ e, ⋃ i, U e i = e.val.target)
    (T : ∀ e i, OpenPartialHomeomorph (V(d) × N e i) X)
    (hs : ∀ e i, (T e i).source = U e i ×ˢ univ)
    (hT : ∀ e i, ContMDiffOn (I(d).prod I(r)) I(n) ω (T e i) (T e i).source)
    (hR : ∀ e i, ContMDiffOn I(n) (I(d).prod I(r)) ω (T e i).symm (T e i).target)
    (ht : ∀ e i, (T e i).target = Z ⁻¹' (e.val.source ∩ e.val ⁻¹' U e i))
    (hbase : ∀ e i, ∀ x ∈ (T e i).target, ((T e i).symm x).1 = e.val (Z x)) :
    ∃ κ : ∀ e, ι e → ℝ, (∀ e i, 0 < κ e i) ∧
    ∃ E : ∀ e i z, z ∈ U e i → Dual ℂ (CanonicalLine d Y (e.val.symm z)) ≃ₗ[ℂ]
        ↥(anticanonicalImage (fun p ↦ T e i (z,p))),
      (∀ e i z (hz : z ∈ U e i) β (f : Chart r (N e i)) p, p ∈ f.val.source →
        (E e i z hz β).val p =
          ((κ e i : ℂ) * β (canonicalFrame e.val (e.val.symm z))) •
            (canonicalFrame f.val p ⊗ₜ[ℂ]
              anticanonicalFrame (directFamilyChart (P e i) (T e i) f) (T e i (z,p)))) ∧
      ∀ Θ : PositiveVolume n X,
      (∀ (q : Chart n X) z, z ∈ q.val.target → ∀ u, 0 ≤ (ricciVolume Θ).val q z ![u,I • u]) →
      letI : MeasurableSpace X := borel X
      letI : MeasurableSpace Y := borel Y
      let ν := (hw.measureOfVolume Θ).map Z
      ∃ Ω : PositiveVolume d Y,
        (∀ e, ∀ z ∈ e.val.target, ∀ v, 0 ≤ (ricciVolume Ω).val e z ![v,I • v]) ∧
        (∀ (e : Chart d Y), let a := euclideanChart e
          (ν.restrict a.source).map a = (volume.restrict a.target).withDensity
            (fun q ↦ ENNReal.ofReal (2 ^ d * Ω.density e ((euclideanModelEquiv d).symm q)))) ∧
        (∀ e i z (hz : z ∈ U e i) (Γ : PositiveVolume r (N e i)) β,
          letI : MeasurableSpace (N e i) := borel (N e i)
          let H := fun p ↦ anticanonicalNormSq Θ Γ p (T e i (z,p)) ((E e i z hz β).val p)
          Integrable H ((hb e i).measureOfVolume Γ) ∧
            (∫ p, H p ∂(hb e i).measureOfVolume Γ) =
              anticanonicalLineNormSq Ω (e.val.symm z) β) ∧
        (∀ [T2Space Y] [SigmaCompactSpace Y] {γ : ↥(closedForms d Y)} (hγ : IsPositiveForm γ),
          hγ.measureOfVolume Ω = ν) := by
  obtain ⟨C,hC,h⟩ :=
    exists_directImage_of_holomorphic_bundle hw Z hb P U hcover T hs hT hR ht hbase
  have h2 := pow_pos (show (0 : ℝ) < 2 from zero_lt_two) d
  let κ := fun e i ↦ Real.sqrt (C e i / 2 ^ d)
  have hκ (e : Chart d Y) (i : ι e) : 0 < κ e i :=
    Real.sqrt_pos.mpr (div_pos (hC e i) h2)
  have hm (e : Chart d Y) (i : ι e) (z : V(d)) (hz : z ∈ U e i) : z ∈ e.val.target := by
    rw [← hcover e]
    exact mem_iUnion.mpr ⟨i,hz⟩
  choose E hE hmass using fun e i z hz ↦ normalized_fiber (hb e i) (P e i) (T e i)
    (hT e i) (hR e i) e z (hm e i z hz) (fun p ↦ by rw [hs e i]; exact ⟨hz,trivial⟩) (hκ e i)
  refine ⟨κ,hκ,E,hE,fun Θ hn ↦ ?_⟩
  obtain ⟨Ω,hr,hμ,hΩ,hvol⟩ := h Θ hn
  refine ⟨Ω,hr,hμ,?_,hvol⟩
  intro e i z hz Γ β
  let : MeasurableSpace (N e i) := borel (N e i)
  obtain ⟨hi,he⟩ := hmass e i z hz Θ Γ β
  refine ⟨hi,he.trans ?_⟩
  rw [anticanonicalLineNormSq_chart Ω e (e.val.map_target (hm e i z hz)),
    e.val.right_inv (hm e i z hz)]
  apply congrArg (_ * ·)
  dsimp only [κ]
  rw [Real.sq_sqrt (div_pos (hC e i) h2).le,div_mul_eq_mul_div,← hΩ e i z hz,
    mul_div_cancel_left₀ _ h2.ne']

end LeanGeometry.Kahler
