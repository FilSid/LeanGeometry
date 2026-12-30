module

import LeanGeometry.Analysis.MomentConvexChartTransport
import LeanGeometry.Analysis.MomentLevel
import Mathlib.Util.AssertNoSorry

open LeanGeometry Filter Metric Set Topology

variable {X Y E F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

example {f : X → E} {U : Set X} (hf : TauCeti.IsConvexChart f U)
    {S : Set Y} (ho : IsOpen S) (hc : IsConnected S) :
    TauCeti.IsConvexChart (f ∘ Prod.fst) (U ×ˢ S) :=
  isConvexChart_comp_fst hf ho hc

assert_no_sorry LeanGeometry.isConvexChart_comp_fst

example {f : X → E} {U : Set X} (hf : TauCeti.IsConvexChart f U) (a : E ≃ᴬ[ℝ] F) :
    TauCeti.IsConvexChart (a ∘ f) U :=
  isConvexChart_continuousAffineEquiv_comp hf a

assert_no_sorry LeanGeometry.isConvexChart_continuousAffineEquiv_comp

example {f : X → E} {g : Y → E}
    (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source)
    (he : f =ᶠ[𝓝 x] g ∘ e)
    (hg : ∀ W ∈ 𝓝 (e x), ∃ U ⊆ W, e x ∈ U ∧ TauCeti.IsConvexChart g U)
    (W : Set X) (hW : W ∈ 𝓝 x) :
    ∃ U ⊆ W, x ∈ U ∧ TauCeti.IsConvexChart f U :=
  exists_isConvexChart_of_openPartialHomeomorph e hx he hg W hW

assert_no_sorry LeanGeometry.exists_isConvexChart_of_openPartialHomeomorph

-- The moment normal form need hold only as a germ. The final coordinates
-- are ignored, and all model dimensions may vary with the point.
-- Connectedness is tested on the lift of a linear component.
example {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [T2Space Y] [ConnectedSpace Y] {p : Y → X} (hp : IsLocalHomeomorph p)
    (hpc : IsProperMap p) {μ : X → A} (hμ : IsProperMap μ)
    (hmodel : ∀ x : X, ∃ (n m k d : ℕ)
      (e : OpenPartialHomeomorph X (((Fin m → ℝ) × (Fin n → ℂ)) × (Fin d → ℝ)))
      (a : ((Fin m → ℝ) × (Fin k → ℝ)) ≃ᴬ[ℝ] A) (α : Fin n → Fin k → ℝ),
      x ∈ e.source ∧ (e x).1.2 = 0 ∧
      ∀ᶠ z in 𝓝 x, μ z = a ((e z).1.1, ∑ i, ‖(e z).1.2 i‖ ^ 2 • α i))
    (L : A →ₗ[ℝ] ℝ) (t : ℝ) :
    IsPreconnected {y | L (μ (p y)) = t} := by
  refine isPreconnected_level_comp_of_isConvexChart hμ ?_ hp hpc L t
  intro x
  obtain ⟨n, m, k, d, e, a, α, hx, hz, he⟩ := hmodel x
  let g := fun z : (Fin m → ℝ) × (Fin n → ℂ) ↦ (z.1, ∑ i, ‖z.2 i‖ ^ 2 • α i)
  refine exists_isConvexChart_of_openPartialHomeomorph (g := a ∘ (g ∘ Prod.fst)) e hx he ?_
  intro W hW
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hW
  refine ⟨_, hrW, mem_ball_self hr, ?_⟩
  have hc : IsConnected (ball (e x).2 r) :=
    ⟨⟨_, mem_ball_self hr⟩, (convex_ball _ _).isPreconnected⟩
  have heq : e x = (((e x).1.1, 0), (e x).2) := Prod.ext (Prod.ext rfl hz) rfl
  conv_rhs => rw [heq, ← ball_prod_same]
  exact isConvexChart_continuousAffineEquiv_comp
    (isConvexChart_comp_fst (isConvexChart_momentModel_ball α (e x).1.1 hr) isOpen_ball hc) a
