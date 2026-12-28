module

public import LeanGeometry.Bridges.Kahler.PrimitiveBlocks
public import LeanGeometry.Geometry.Kahler.FiberChart

/-! # The weak metric limit over a regular fiber

Apply the horizontal-block test in product coordinates constructed
from the regular projection. The section passes through the prescribed
point. Both pullbacks use the same limiting tensor on the total space.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Set Matrix MeasureTheory TopologicalSpace
open scoped Distributions Topology Manifold ContDiff ComplexOrder

variable {n k r d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
local notation "V(" j ")" => (Fin j → ℂ)
local notation "E(" j ")" => EuclideanSpace ℂ (Fin j)
variable [ChartedSpace V(n) X] [IsManifold 𝓘(ℂ, V(n)) ω X]

/-- The limit of the rescaled metrics in local product coordinates
has only a horizontal block. This block represents the weak Hessian of
the descended function divided by the shrinker scale. -/
@[expose] def HasLocalFiberBlocks (w : ↥(closedForms n X)) (Φ : Flow ℝ X) (a : ℝ)
    (σ : Fin n ≃ Fin k ⊕ Fin r) (π : X → Y) (p : Y → V(d)) (H : Y → ℝ) : Prop :=
  ∀ (e : Chart n X) x, x ∈ e.val.source →
    ∀ g : OpenPartialHomeomorph Y V(k), IsEmbeddedChartAt p g (π x) →
    π x ∈ regularValues n k π p →
    ∃ (P : OpenPartialHomeomorph V(n) V(n)) (S : V(k) → V(n))
      (D : Opens E(n)) (B : Opens E(k)),
      e.val x ∈ P.target ∧ S (g (π x)) = e.val x ∧ euclideanModelEquiv n (P.symm (e.val x)) ∈ D ∧
      euclideanModelEquiv k (g (π x)) ∈ B ∧
      (∀ y ∈ D, let v := (euclideanModelEquiv n).symm y
        v ∈ P.source ∧ P v ∈ e.val.target ∧ ContDiffAt ℂ ω P v ∧ ContDiffAt ℂ ω P.symm (P v) ∧
        π (e.val.symm (P v)) = g.symm (horizontalProjection σ v) ∧
        euclideanModelEquiv k (horizontalProjection σ v) ∈ B) ∧
      (∀ y ∈ B, let u := (euclideanModelEquiv k).symm y
        u ∈ g.target ∧ g.symm u ∈ regularValues n k π p ∧ IsEmbeddedChartAt p g (g.symm u) ∧
        S u ∈ e.val.target ∧ S u ∈ P.target ∧ ContDiffAt ℂ ω S u ∧
        π (e.val.symm (S u)) = g.symm u ∧ euclideanModelEquiv n (P.symm (S u)) ∈ D) ∧
      let b (y : E(k)) := H (g.symm ((euclideanModelEquiv k).symm y)) / a
      let A z := limUnder atTop (rescaledMetricMatrix w Φ a e z)
      let β := fun y : E(k) ↦
        let u := (euclideanModelEquiv k).symm y
        let J := LinearMap.toMatrix' (fderiv ℂ S u).toLinearMap
        Jᴴ * A (S u) * J
      (∀ y ∈ B, (β y).PosSemidef) ∧
      (∀ v : V(k), let L := fun y ↦ 2 * (star v ⬝ᵥ (β y *ᵥ v)).re
        LocallyIntegrableOn L B volume ∧ ∀ η : 𝓓(B, ℝ),
          (∫ y, weakLevi η (euclideanModelEquiv k v) y * b y) = ∫ y, η y * L y) ∧
      ∀ᵐ y ∂volume.restrict D, let z := (euclideanModelEquiv n).symm y
        let u := euclideanModelEquiv k (horizontalProjection σ z)
        let J := LinearMap.toMatrix' (fderiv ℂ P z).toLinearMap
        (Jᴴ * A (P z) * J).submatrix σ.symm σ.symm = fromBlocks (β u) 0 0 0

/-- Descent on the regular locus alone yields the horizontal blocks.
The function on the base may take arbitrary values elsewhere. -/
theorem hasLocalFiberBlocks_of_regular_descent (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    {a : ℝ} (ha : 0 < a) {U : ℝ → X → ℝ} {G : X → ℝ}
    (hU : TendstoLocallyUniformly U (fun x ↦ G x / a) atTop)
    (hd : ∀ (s : ℝ) (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℝ 2 (U s ∘ e.val.symm) z ∧ ∀ u v,
        Real.exp (-2 * a * s) * pullbackPairing w (Φ s) e z u v =
          Real.exp (-2 * a * s) * w.val e z ![u,v] + localDDC (U s ∘ e.val.symm) z ![u,v])
    (hm : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V(n),
      let H (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t)
    (σ : Fin n ≃ Fin k ⊕ Fin r) {π : X → Y} {p : Y → V(d)} {H : Y → ℝ}
    (hπ : IsProperMap π) (hp : Continuous p)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((p ∘ π) ∘ e.val.symm) z)
    (hH : ∀ x, π x ∈ regularValues n k π p → G x = H (π x)) :
    HasLocalFiberBlocks w Φ a σ π p H := by
  intro e x hx g hg hr
  obtain ⟨P, S, D, B, hP, hS, hxD, hxB, hD, hB⟩ :=
    exists_regular_product_chart σ hπ hp hh e hx hg hr
  refine ⟨P, S, D, B, hP, hS, hxD, hxB, hD, hB, ?_⟩
  let b (y : E(k)) := H (g.symm ((euclideanModelEquiv k).symm y)) / a
  apply ae_horizontal_of_eqOn w Φ ha hU hd hm σ D B e e P S b
  · intro y hy
    obtain ⟨-, h₁, h₂, -⟩ := hD y hy
    exact ⟨h₁, h₂.of_le (by simp)⟩
  · intro y hy
    obtain ⟨-, -, -, h₁, -, h₂, -⟩ := hB y hy
    exact ⟨h₁, h₂.of_le (by simp)⟩
  · intro y hy
    obtain ⟨-, hr', -, -, -, -, he, -⟩ := hB y hy
    dsimp only [b]
    rw [hH _ (by rw [he]; exact hr'), he]
  · intro y hy
    obtain ⟨-, -, -, -, he, hm⟩ := hD y hy
    refine ⟨hm, ?_⟩
    dsimp only [b]
    have hr' := (hB _ hm).2.1
    rw [(euclideanModelEquiv k).symm_apply_apply] at hr'
    rw [hH _ (by rw [he]; exact hr'), he, (euclideanModelEquiv k).symm_apply_apply]

/-- No product chart, section or derivative of the descended potential
needs to be supplied to obtain the horizontal-block formula. -/
theorem hasLocalFiberBlocks_of_descent (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    {a : ℝ} (ha : 0 < a) {U : ℝ → X → ℝ} {G : X → ℝ}
    (hU : TendstoLocallyUniformly U (fun x ↦ G x / a) atTop)
    (hd : ∀ (s : ℝ) (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℝ 2 (U s ∘ e.val.symm) z ∧ ∀ u v,
        Real.exp (-2 * a * s) * pullbackPairing w (Φ s) e z u v =
          Real.exp (-2 * a * s) * w.val e z ![u,v] + localDDC (U s ∘ e.val.symm) z ![u,v])
    (hm : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V(n),
      let H (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t)
    (σ : Fin n ≃ Fin k ⊕ Fin r) {π : X → Y} {p : Y → V(d)} {H : Y → ℝ}
    (hπ : IsProperMap π) (hp : Continuous p)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((p ∘ π) ∘ e.val.symm) z)
    (hH : ∀ x, G x = H (π x)) :
    HasLocalFiberBlocks w Φ a σ π p H :=
  hasLocalFiberBlocks_of_regular_descent w Φ ha hU hd hm σ hπ hp hh (fun x _ ↦ hH x)

end LeanGeometry.Kahler
