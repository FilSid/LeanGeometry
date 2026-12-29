module

public import LeanGeometry.Geometry.Kahler.HorizontalLeviPullback
import LeanGeometry.Geometry.Kahler.HorizontalFlatBase

/-! # Riemannian submersions onto a Levi metric

When the differential factors through the raised Levi projection, a
surjective holomorphic submersion carries the horizontal metric onto a
positive base Levi form. This also gives horizontal involutivity and total
geodesy for the varying base metric in Xu–Zhang's proof of Theorem 1.2.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Filter Matrix Set
open scoped ContDiff Manifold Topology

local notation "V(" j ")" => (Fin j → ℂ)
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

/-- The differential of a surjective holomorphic submersion is an isometry
on the image of the raised Levi projection when it factors through that
projection. The base Levi form is positive and the horizontal distribution
is involutive and totally geodesic. -/
theorem IsPositiveForm.levi_submersion_of_projection (hw : IsPositiveForm w)
    (Z : X → V(d)) (ho : Function.Surjective Z)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hsub : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (Z ∘ e.val.symm) z))
    (p : FunR) (H : V(d) → ℝ) (hH : ContDiff ℝ ∞ H) (hp : ∀ x, p x = H (Z x))
    (hP : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P)
    (hD : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      let D := fderiv ℂ (Z ∘ e.val.symm) z
      ∀ v, D (P *ᵥ v) = D v) :
    (∀ q v, v ≠ 0 → 0 < localDDC H q ![v, I • v]) ∧
    (∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      let D := fderiv ℂ (Z ∘ e.val.symm) z
      (∀ v, P *ᵥ v = 0 ↔ D v = 0) ∧ BijOn D (range P.mulVec) univ ∧
      ∀ u v, P *ᵥ u = u →
        w.val e z ![u, I • v] = localDDC H (Z (e.val.symm z)) ![D u, I • D v]) ∧
    ∀ (e : Chart n X) (y : E), S y ∈ e.val.target →
      ∀ {U W : E → E}, DifferentiableAt ℝ U y → DifferentiableAt ℝ W y →
      (∀ᶠ x in 𝓝 y, ((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ
        S (U x) = S (U x)) →
      (∀ᶠ x in 𝓝 y, ((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ
        S (W x) = S (W x)) →
      let P := (metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)
      let L := fderiv ℝ W y (U y) - fderiv ℝ U y (W y)
      let D := chartRealCovDeriv w e W y (U y)
      P *ᵥ S L = S L ∧ P *ᵥ S D = S D := by
  have hfix (e : Chart n X) z (hz : z ∈ e.val.target) (u : V(n)) :
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P *ᵥ (P *ᵥ u) = P *ᵥ u := by
    dsimp only
    rw [mulVec_mulVec, ← sq, hP e z hz]
  have hpos (q v : V(d)) (hv : v ≠ 0) : 0 < localDDC H q ![v, I • v] := by
    obtain ⟨x, rfl⟩ := ho q
    let e := achart V(n) x
    have he : x ∈ e.val.source := mem_chart_source _ _
    let z := e.val x
    have hz : z ∈ e.val.target := e.val.map_source he
    let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
    let D := fderiv ℂ (Z ∘ e.val.symm) z
    obtain ⟨u, hu⟩ : ∃ u, D u = v := hsub e z hz v
    have hd : D (P *ᵥ u) = v := (hD e z hz u).trans hu
    have hne : P *ᵥ u ≠ 0 := by
      intro hzero
      rw [hzero, map_zero] at hd
      exact hv hd.symm
    have hpair := hw.pairing_eq_levi_of_horizontal Z hh p H hH hp e hz
      (P *ᵥ u) (P *ᵥ u) (hfix e z hz u)
    change w.val e z ![P *ᵥ u, I • (P *ᵥ u)] =
      localDDC H (Z (e.val.symm z)) ![D (P *ᵥ u), I • D (P *ᵥ u)] at hpair
    rw [e.val.left_inv he, hd] at hpair
    rw [← hpair]
    exact hw e z hz _ hne
  have hnondeg (q v : V(d)) (hv : localDDC H q ![v, I • v] = 0) : v = 0 := by
    by_contra hne
    exact (hpos q v hne).ne' hv
  refine ⟨hpos, ?_, ?_⟩
  · intro e z hz P D
    obtain ⟨hk, -, hi⟩ := hw.horizontal_isometry_of_local_levi_pullback p e hz
      ((hh e z hz).of_le (by simp)) (hH.contDiffAt.of_le (by simp))
      (Eventually.of_forall fun _ ↦ hp _) (hnondeg (Z (e.val.symm z)))
    refine ⟨hk, ⟨fun _ _ ↦ mem_univ _, ?_, ?_⟩, hi⟩
    · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ huv
      have hzero : D (P *ᵥ u - P *ᵥ v) = 0 := by rw [map_sub, huv, sub_self]
      have hz' : P *ᵥ (P *ᵥ u - P *ᵥ v) = 0 := (hk _).2 hzero
      rw [mulVec_sub, hfix e z hz u, hfix e z hz v] at hz'
      exact sub_eq_zero.mp hz'
    · intro v _
      obtain ⟨u, hu⟩ := hsub e z hz v
      exact ⟨P *ᵥ u, mem_range_self u, (hD e z hz u).trans hu⟩
  · intro e y hy U W hU hW hUh hWh
    exact hw.horizontal_of_levi_pullback Z hh p H hH hp hnondeg e hy hU hW hUh hWh (hP e _ hy)

end LeanGeometry.Kahler
