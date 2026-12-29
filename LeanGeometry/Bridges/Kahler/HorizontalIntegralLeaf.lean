module

public import LeanGeometry.Bridges.Kahler.HorizontalFlowSection
import LeanGeometry.Geometry.Kahler.HorizontalPlot
import LeanGeometry.Geometry.Kahler.HorizontalLeafHomothety

/-! # Maximal horizontal leaves before the second Bochner formula

The backward flow limit is a first integral. Its fibers carry entire
holomorphic sections whose tangent maps invert the horizontal differential.
The induced Kähler form is translation invariant by contraction to the
center. The proof uses the original submersion without a metric on its
base, and does not assume parallelism of the horizontal projection.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter Set
open scoped Manifold ContDiff Topology
open Real (exp)

universe u
local notation "V(" j ")" => (Fin j → ℂ)
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] [T3Space X] {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

/-- The leaf through every point is a closed holomorphic section of the
submersion with constant induced metric. It contains every connected
horizontal plot that meets it. The inverse of the differential on
horizontal vectors is the derivative of that same section. -/
theorem IsPositiveForm.exists_flat_leaf_of_gradient_dilations (hw : IsPositiveForm w)
    (hc : IsCompleteMetric w) (p : FunR) (hp : ∀ x, hw.gradientSq p x = 2 * p x)
    (Ψ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn p (fun t ↦ Ψ t x) univ)
    (hscale : ∀ t x, p (Ψ t x) = exp (2 * t) * p x)
    (hdFlow : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Ψ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Ψ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    {Z : X → V(d)} (hZc : Continuous Z) (hk : IsCompact (Z ⁻¹' {0}))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hsub : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (Z ∘ e.val.symm) z))
    (hZ : ∀ t x, Z (Ψ t x) = exp t • Z x)
    (hker : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ v = 0 ↔
        fderiv ℂ (Z ∘ e.val.symm) z v = 0) (x : X) :
    ∃ L : V(d) → X, Continuous L ∧ IsClosed (range L) ∧ L (Z x) = x ∧
      (∀ z, Z (L z) = z) ∧ (∀ t z, Ψ t (L z) = L (exp t • z)) ∧
      (∀ (e : Chart n X) t, L t ∈ e.val.source →
        let z := e.val (L t)
        let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
        let D := fderiv ℂ (Z ∘ e.val.symm) z
        let J := fderiv ℂ (e.val ∘ L) t
        ContDiffAt ℂ ω (e.val ∘ L) t ∧ (∀ v, D (J v) = v) ∧
        (∀ v, J (D v) = P *ᵥ v) ∧ (∀ u, P *ᵥ J u = J u) ∧
        ∀ q : Chart n X, L 0 ∈ q.val.source → ∀ u v,
          w.val e z ![J u, J v] =
            w.val q (q.val (L 0)) ![fderiv ℂ (q.val ∘ L) 0 u, fderiv ℂ (q.val ∘ L) 0 v]) ∧
      ∀ (A : Type u) [NormedAddCommGroup A] [NormedSpace ℝ A] (Ω : Set A),
        IsOpen Ω → IsPreconnected Ω → ∀ γ : A → X, ContinuousOn γ Ω →
        (∀ t ∈ Ω, ∀ e : Chart n X, γ t ∈ e.val.source →
          let z := e.val (γ t)
          let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
          DifferentiableAt ℝ (e.val ∘ γ) t ∧
          ∀ v, P *ᵥ fderiv ℝ (e.val ∘ γ) t v = fderiv ℝ (e.val ∘ γ) t v) →
        ∀ t ∈ Ω, γ t ∈ range L → ∀ b ∈ Ω, γ b ∈ range L := by
  obtain ⟨R, hRc, -, -, hk', hsec⟩ :=
    hw.exists_section_of_gradient_dilations hc p hp Ψ hγ hscale hdFlow hZc hk hh hsub hZ
  obtain ⟨L, hLc, hL, hmem, hhol, heqL⟩ := hsec x
  have heq (y : X) : y ∈ range L ↔ R y = R x := by
    rw [hmem]
    exact ⟨by rintro ⟨t, rfl⟩; rw [hL], fun h ↦ ⟨Z y, h⟩⟩
  have hcst (t) := (heq _).mp (mem_range_self (f := L) t)
  refine ⟨L, hLc, ?_, (hmem x).mp rfl, hL, heqL, ?_, ?_⟩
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
      obtain ⟨hr', hkerR⟩ := hk' e q z hz hq
      have he : (q.val ∘ R ∘ e.val.symm) ∘ (e.val ∘ L) =ᶠ[𝓝 t] fun _ ↦ q.val (R x) := by
        filter_upwards [hlocal] with a ha
        simp only [Function.comp_apply, e.val.left_inv ha, hcst]
      have h := he.fderiv_eq (𝕜 := ℂ)
      rw [fderiv_comp t (hr'.differentiableAt (by simp)) hJ, fderiv_const_apply] at h
      exact (hkerR _).mp (DFunLike.congr_fun h v)
    refine ⟨hhol e t ht, hd, ?_, hfix, fun q hq ↦
      hw.horizontal_pairing_eq_at_zero p Ψ hγ hscale hdFlow L hLc hhol heqL e q t ht hq⟩
    intro v
    have hu : P *ᵥ (J (D v) - v) = 0 :=
      (hker e z hz _).mpr ((map_sub D _ _).trans (sub_eq_zero.mpr (hd _)))
    rwa [mulVec_sub, hfix, sub_eq_zero] at hu
  · intro A _ _ Ω ho hcon γ hγ hvel t ht htL b hb
    apply (heq _).mpr
    refine Eq.trans (eq_of_fderiv_comp_eq_zero (n := n) (m := n) ho hcon hγ hRc ?_ hb ht) ((heq _).mp htL)
    intro a ha e q he hq
    have hz := e.val.map_source he
    obtain ⟨h1, h2⟩ := hk' e q (e.val (γ a)) hz (by rwa [e.val.left_inv he])
    obtain ⟨hg, hv⟩ := hvel a ha e he
    exact ⟨h1.differentiableAt (by simp), hg, fun v ↦ (h2 _).mpr (hv v)⟩

end LeanGeometry.Kahler
