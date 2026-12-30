module

import LeanGeometry.Topology.OrbitQuotientSlice
import LeanGeometry.Bridges.Kahler.ShrinkerCircleStabilizer
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry LeanGeometry.Kahler MulAction Filter Set
open scoped Manifold ContDiff Topology

example {G X S : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ProperSMul G X] [TopologicalSpace S]
    (H : Subgroup G) [Finite H] [MulAction H S] [ContinuousConstSMul H S]
    (σ : S → X) (s₀ : S) (hH : H = stabilizer G (σ s₀))
    (hfix : ∀ h : H, h • s₀ = s₀)
    (heq : ∀ᶠ s in 𝓝 s₀, ∀ h : H, σ (h • s) = h.val • σ s)
    (hloc : IsLocalHomeomorphOn (fun p : G × S ↦ p.1 • σ p.2) {(1, s₀)})
    {W : Set S} (hW : W ∈ 𝓝 s₀) :
    ∃ U : SubMulAction H S, IsOpen (U : Set S) ∧ s₀ ∈ U ∧ (U : Set S) ⊆ W ∧
      ContinuousOn σ U ∧
      (∀ s ∈ U, ∀ t ∈ U, ∀ g : G,
        g • σ s = σ t ↔ ∃ h : H, h.val = g ∧ h • s = t) ∧
      (∀ s ∈ U, stabilizer G (σ s) = (stabilizer H s).map H.subtype) ∧
      ∃ V : Set (orbitRel.Quotient G X), IsOpen V ∧ Quotient.mk (orbitRel G X) (σ s₀) ∈ V ∧
        ∃ f : orbitRel.Quotient H U ≃ₜ V,
          ∀ s : U, (f (Quotient.mk (orbitRel H U) s) : orbitRel.Quotient G X) =
            Quotient.mk (orbitRel G X) (σ s.val) :=
  exists_orbitQuotientSlice H σ s₀ hH hfix heq hloc hW

-- At an invariant Hamiltonian level, the ambient stabilizer acts on
-- the transverse complex slice. Its orbit relation is the restricted
-- circle orbit relation, including points with nontrivial isotropy.
variable {n m : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    [MulAction Circle X] [ContinuousSMul Circle X] {w : ↥(closedForms n X)}
local notation "S" => (Fin m → ℂ)

example (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hgen : ∀ (y : X) (e : Chart n X), y ∈ e.val.source →
      HasDerivAt (fun t ↦ e.val (Circle.exp t • y)) (Complex.I • hw.chartGradient f e (e.val y)) 0)
    (t : ℝ) (hreg : TauCeti.IsRegularValue 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) f t)
    (x : hw.circleLevel f hgen t) (A : MulAction (stabilizer Circle x.val) S) :
    letI := A
    -- Select the given action on the slice, which can differ from
    -- coordinatewise multiplication by the ambient circle.
    letI : SMul (stabilizer Circle x.val) S := A.toSMul
    ∀ [ContinuousConstSMul (stabilizer Circle x.val) S],
      (∀ h : stabilizer Circle x.val, h • (0 : S) = 0) →
      ∀ σ : S → hw.circleLevel f hgen t, σ 0 = x →
      (∀ᶠ s in 𝓝 (0 : S), ∀ h : stabilizer Circle x.val, σ (h • s) = h.val • σ s) →
      IsLocalHomeomorphOn (fun p : Circle × S ↦ p.1 • σ p.2) {(1, 0)} →
    ∃ U : SubMulAction (stabilizer Circle x.val) S, IsOpen (U : Set S) ∧ (0 : S) ∈ U ∧
      (∀ s ∈ U, ∀ r ∈ U, σ s ∈ orbit Circle (σ r) ↔ s ∈ orbit (stabilizer Circle x.val) r) ∧
      ∃ V : Set (orbitRel.Quotient Circle (hw.circleLevel f hgen t)), IsOpen V ∧
        Quotient.mk (orbitRel Circle _) x ∈ V ∧
        Nonempty (orbitRel.Quotient (stabilizer Circle x.val) U ≃ₜ V) := by
  let := A
  let : SMul (stabilizer Circle x.val) S := A.toSMul
  intro _ hfix σ hσ heq hloc
  let Y := hw.circleLevel f hgen t
  let : ContinuousSMul Circle Y :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  let := TauCeti.properSMul_of_compactSpace Circle Y
  let H := stabilizer Circle x.val
  have hH : H = stabilizer Circle (σ 0) := by
    rw [hσ, SubMulAction.stabilizer_of_subMul]
  let : Finite H := hw.finite_stabilizer_of_regular f hgen t hreg x.val x.property
  obtain ⟨U, ho, hu, -, -, hm, -, V, hv, hx, e, -⟩ :=
    exists_orbitQuotientSlice H σ 0 hH hfix heq hloc univ_mem
  rw [hσ] at hx
  refine ⟨U, ho, hu, ?_, V, hv, hx, ⟨e⟩⟩
  intro s hs r hr
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨h, -, he⟩ := (hm r hr s hs g).mp hg
    exact ⟨h, he⟩
  · rintro ⟨h, he⟩
    exact ⟨h.val, (hm r hr s hs _).mpr ⟨h, rfl, he⟩⟩

assert_no_sorry LeanGeometry.exists_orbitQuotientSlice
