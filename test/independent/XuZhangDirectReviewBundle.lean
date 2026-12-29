import LeanGeometry.Bridges.Kahler.DirectImageBundle
import LeanGeometry.Bridges.Kahler.AnticanonicalImageDensity
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA MeasureTheory Complex Set Function Matrix
open scoped Manifold ContDiff Topology TensorProduct

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {d n r : ℕ} {X Y : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] [T2Space X] [SigmaCompactSpace X]
  [TopologicalSpace Y] [ChartedSpace V(d) Y] [IsManifold I(d) ω Y]
  {ι : Chart d Y → Type*} {N : ∀ e, ι e → Type*}
  [∀ e i, TopologicalSpace (N e i)] [∀ e i, ChartedSpace V(r) (N e i)]
  [∀ e i, IsManifold I(r) ω (N e i)] [∀ e i, T2Space (N e i)]
  [∀ e i, CompactSpace (N e i)] [∀ e i, ConnectedSpace (N e i)]
  {b : ∀ e i, ↥(closedForms r (N e i))} {w : ↥(closedForms n X)}

/- One pushed volume for all charts on an arbitrary complex base,
   with its true vertical L² determinant quotient on every patch. -/
example (hw : IsPositiveForm w) (hb : ∀ e i, IsPositiveForm (b e i))
    (π : X → Y) (U : ∀ e, ι e → Set V(d)) (P : ∀ e, ι e → V(n) ≃L[ℂ] (V(d) × V(r)))
    (T : ∀ e i, OpenPartialHomeomorph (V(d) × N e i) X)
    (hu : ∀ e, ⋃ i, U e i = e.val.target)
    (hs : ∀ e i, (T e i).source = U e i ×ˢ univ)
    (ht : ∀ e i, (T e i).target = π ⁻¹' (e.val.source ∩ e.val ⁻¹' U e i))
    (heq : ∀ e i x, x ∈ (T e i).target → ((T e i).symm x).1 = e.val (π x))
    (hT : ∀ e i, ContMDiffOn (I(d).prod I(r)) I(n) ω (T e i) (T e i).source)
    (hTi : ∀ e i, ContMDiffOn I(n) (I(d).prod I(r)) ω (T e i).symm (T e i).target)
    (hR : ∀ (q : Chart n X) z, z ∈ q.val.target → ∀ u, 0 ≤ hw.ricci.val q z ![u,I • u]) :
    letI : MeasurableSpace X := borel X
    letI : MeasurableSpace Y := borel Y
    ∃ (Ω : PositiveVolume d Y) (K : ∀ e, ι e → ℝ), (∀ e i, 0 < K e i) ∧
      (∀ e z, z ∈ e.val.target → ∀ v, 0 ≤ (ricciVolume Ω).val e z ![v,I • v]) ∧
      (∀ e : Chart d Y, let A := euclideanChart e
        (((hw.measureOfVolume hw.volume).map π).restrict A.source).map A =
          (volume.restrict A.target).withDensity
            (fun q ↦ ENNReal.ofReal (2 ^ d * Ω.density e ((euclideanModelEquiv d).symm q)))) ∧
      ∀ e i, letI : MeasurableSpace (N e i) := borel (N e i)
        ∀ y ∈ U e i, ∃ (L : ℂ ≃ₗ[ℂ] ↥(anticanonicalImage (fun p ↦ T e i (y,p))))
          (Γ : PositiveVolume r (N e i)),
          let H := fun p ↦ anticanonicalNormSq hw.volume Γ p (T e i (y,p)) ((L 1).val p)
          (∀ (a : Chart r (N e i)) (q : Chart n X) z, z ∈ a.val.target →
            T e i (y,a.val.symm z) ∈ q.val.source →
            let F := fun t : V(d) × V(r) ↦ q.val (T e i (t.1,a.val.symm t.2))
            let J := LinearMap.toMatrix' (fderiv ℂ (fun v ↦ F (y,v)) z).toLinearMap
            let G := metricMatrix w q (F (y,z))
            let D := (fderiv ℂ (F ∘ P e i) ((P e i).symm (y,z))).toLinearMap.det
            Γ.density a z = (Jᴴ * G * J).det.re ∧
            H (a.val.symm z) = normSq D * G.det.re / (Jᴴ * G * J).det.re) ∧
          Integrable H ((hb e i).measureOfVolume Γ) ∧
          2 ^ d * Ω.density e y = K e i * ∫ p, H p ∂(hb e i).measureOfVolume Γ := by
  let : MeasurableSpace X := borel X
  let : MeasurableSpace Y := borel Y
  obtain ⟨K,hK,hF⟩ := exists_directImage_of_holomorphic_bundle hw π hb P U hu T hs hT hTi ht heq
  obtain ⟨Ω,hp,hmap,hM,-⟩ := hF hw.volume hR
  refine ⟨Ω,K,hK,hp,hmap,?_⟩
  intro e i
  let : MeasurableSpace (N e i) := borel (N e i)
  intro y hy
  have hmem (p : N e i) : (y,p) ∈ (T e i).source := by rw [hs e i]; exact ⟨hy,trivial⟩
  obtain ⟨L,Γ,-,hpoint,hi,h⟩ := hw.exists_anticanonicalImage_directFamily
    (hb e i) (P e i) (T e i) (hT e i) (hTi e i) y hmem
  refine ⟨L,Γ,hpoint,hi,?_⟩
  exact (hM e i y hy).trans (congrArg (K e i * ·) h.symm)

assert_no_sorry exists_directImage_of_holomorphic_bundle
assert_no_sorry IsPositiveForm.exists_anticanonicalImage_directFamily
assert_no_sorry IsPositiveForm.exists_anticanonicalImage_fiber
assert_no_sorry IsPositiveForm.existsUnique_immersionVolume
#print axioms exists_directImage_of_holomorphic_bundle
#print axioms IsPositiveForm.exists_anticanonicalImage_directFamily
#print axioms IsPositiveForm.exists_anticanonicalImage_fiber
#print axioms IsPositiveForm.existsUnique_immersionVolume
