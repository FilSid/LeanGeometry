module

public import LeanGeometry.Bridges.Kahler.HorizontalRetraction
public import LeanGeometry.Geometry.Kahler.HorizontalSubmersionMetric
import LeanGeometry.Geometry.Kahler.HorizontalCoordinateLift
import LeanGeometry.Geometry.Kahler.HorizontalPlot
import LeanGeometry.Geometry.Kahler.SubmersionBochner

/-! # Global Euclidean leaves of a holomorphic submersion

Assume the base has global Euclidean coordinates. Bochner and complete
translations give an entire isometric section through every point, prior
to any product decomposition. Its tangent space is the image of the
raised Levi form, and every connected horizontal plot meeting the
section lies in it. This proves the leaf conclusion used in Xu–Zhang,
Theorem 1.2, for the affine base. It does not require properness or the
soliton equation.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Set Filter Complex
open scoped ContDiff Manifold Topology RealInnerProductSpace

universe u
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
local notation "V(" j ")" => (Fin j → ℂ)
local notation "T" => euclideanModelEquiv n
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

/-- A maximal horizontal leaf through each point, parametrized isometrically
by the whole base. The inverse is the given submersion. Maximality holds
for real differentiable plots of any dimension. -/
theorem IsPositiveForm.exists_euclidean_horizontal_leaf (hw : IsPositiveForm w)
    (hc : IsCompleteMetric w)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v, 0 ≤ hw.ricci.val e z ![v, I • v])
    (Z : X → V(d))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (p : FunR) (hn : ∀ x, 2 * p x = ∑ i, ‖Z x i‖ ^ 2)
    (hsub : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (Z ∘ e.val.symm) z))
    (hP : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P) (x : X) :
    ∃ L : V(d) → X, Continuous L ∧ IsClosed (range L) ∧ L (Z x) = x ∧
      (∀ t, Z (L t) = t) ∧ (∀ t, 2 * p (L t) = ∑ i, ‖t i‖ ^ 2) ∧
      (∀ (e : Chart n X) t, L t ∈ e.val.source →
        let z := e.val (L t)
        let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
        let D := fderiv ℂ (Z ∘ e.val.symm) z
        let J := fderiv ℂ (e.val ∘ L) t
        ContDiffAt ℂ ω (e.val ∘ L) t ∧ (∀ v, D (J v) = v) ∧
        (∀ v, J (D v) = P *ᵥ v) ∧
        (∀ v b, realMetricPairing (w.val e z) (T (J v)) (T (J b)) =
          ⟪euclideanModelEquiv d v, euclideanModelEquiv d b⟫)) ∧
      ∀ (A : Type u) [NormedAddCommGroup A] [NormedSpace ℝ A] (Ω : Set A),
        IsOpen Ω → IsPreconnected Ω → ∀ γ : A → X, ContinuousOn γ Ω →
        (∀ t ∈ Ω, ∀ e : Chart n X, γ t ∈ e.val.source →
          let z := e.val (γ t)
          let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
          DifferentiableAt ℝ (e.val ∘ γ) t ∧
          ∀ v, P *ᵥ fderiv ℝ (e.val ∘ γ) t v = fderiv ℝ (e.val ∘ γ) t v) →
        ∀ t ∈ Ω, γ t ∈ range L → ∀ b ∈ Ω, γ b ∈ range L := by
  have hiso (e : Chart n X) z (hz : z ∈ e.val.target) :=
    hw.horizontal_isometry_of_half_sum_norm_sq Z hh p hn e hz (hsub e z hz) (hP e z hz)
  obtain ⟨s, r, hZ, hI, hs, hr, hss, hrr, hsr, -⟩ :=
    hw.exists_parallel_frame_of_holomorphic_submersion hR Z hh
      (fun e z hz ↦ ⟨_, (hiso e z hz).2.2.2.1, (hiso e z hz).2.2.2.2.surjOn⟩)
  obtain ⟨R, hRc, -, -, hk, hsec⟩ :=
    hw.exists_horizontal_retraction hc s r Z hZ hh hI hs hr hss hrr hsr
  obtain ⟨L, hLc, hL, hmem, hhol⟩ := hsec x
  have heq (y : X) : y ∈ range L ↔ R y = R x := by
    rw [hmem]
    exact ⟨by rintro ⟨t, rfl⟩; rw [hL], fun h ↦ ⟨Z y, h⟩⟩
  have hcst (t) := (heq _).mp (mem_range_self (f := L) t)
  have hsum (e : Chart n X) {z} (hz : z ∈ e.val.target) :=
    hw.raised_eq_sum_of_holomorphic_coordinates p s Z hn (fun y i ↦ by simp [hZ y i]) hh e hz
  refine ⟨L, hLc, ?_, (hmem x).mp rfl, hL, fun t ↦ by rw [hn, hL], ?_, ?_⟩
  · rw [show range L = {y | R y = R x} from Set.ext heq]
    exact isClosed_eq hRc continuous_const
  · intro e t ht z P D J
    have hz : z ∈ e.val.target := e.val.map_source ht
    have hJ := (hhol e t ht).differentiableAt (by simp)
    have hD := (hh e z hz).differentiableAt (by simp)
    have hlocal := hLc.continuousAt.eventually (e.val.open_source.eventually_mem ht)
    have hd (v) : D (J v) = v := by
      have he : (Z ∘ e.val.symm) ∘ (e.val ∘ L) =ᶠ[𝓝 t] id := by
        filter_upwards [hlocal] with a ha
        exact (congrArg Z (e.val.left_inv ha)).trans (hL a)
      have h := he.fderiv_eq (𝕜 := ℂ)
      rw [fderiv_comp t hD hJ, fderiv_id] at h
      exact DFunLike.congr_fun h v
    have hfix (v) : P *ᵥ J v = J v := by
      let q := achart V(n) (R (L t))
      have hq : R (e.val.symm z) ∈ q.val.source := by
        rw [show e.val.symm z = L t from e.val.left_inv ht]
        exact mem_chart_source _ _
      obtain ⟨hr', hk'⟩ := hk e q z hz hq
      have he : (q.val ∘ R ∘ e.val.symm) ∘ (e.val ∘ L) =ᶠ[𝓝 t] fun _ ↦ q.val (R x) := by
        filter_upwards [hlocal] with a ha
        simp only [Function.comp_apply, e.val.left_inv ha, hcst]
      have h := he.fderiv_eq (𝕜 := ℂ)
      rw [fderiv_comp t (hr'.differentiableAt (by simp)) hJ, fderiv_const_apply] at h
      exact (hsum e hz (J v)).trans ((hk' (J v)).mp (DFunLike.congr_fun h v)).symm
    refine ⟨hhol e t ht, hd, ?_, ?_⟩
    · intro v
      calc
        J (D v) = P *ᵥ J (D v) := (hfix _).symm
        _ = P *ᵥ v := by
          rw [hsum e hz, hsum e hz, show fderiv ℂ (Z ∘ e.val.symm) z (J (D v)) = D v from hd _]
    · intro v b
      have h := (hiso e z hz).2.2.2.1 (J v) (J b) ⟨J b, hfix b⟩
      rw [show fderiv ℂ (Z ∘ e.val.symm) z (J v) = v from hd v,
        show fderiv ℂ (Z ∘ e.val.symm) z (J b) = b from hd b] at h
      exact h
  · intro A _ _ Ω ho hcon γ hγ hvel t ht htL b hb
    apply (heq _).mpr
    refine Eq.trans (eq_of_fderiv_comp_eq_zero (n := n) (m := n) ho hcon hγ hRc ?_ hb ht) ((heq _).mp htL)
    intro a ha e q he hq
    have hz := e.val.map_source he
    obtain ⟨h1, h2⟩ := hk e q (e.val (γ a)) hz (by rwa [e.val.left_inv he])
    obtain ⟨hg, hv⟩ := hvel a ha e he
    refine ⟨h1.differentiableAt (by simp), hg, fun v ↦ (h2 _).mpr ?_⟩
    exact (hv v).symm.trans (hsum e hz _)

end LeanGeometry.Kahler
