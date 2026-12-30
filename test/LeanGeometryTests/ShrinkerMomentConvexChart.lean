module

import LeanGeometry.Analysis.MomentConvexChart
import Mathlib.Util.AssertNoSorry

open LeanGeometry Metric Set Topology

variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

example (L : (ι → ℝ) →L[ℝ] E)
    {K : Set (ι → ℝ)} (hK : IsCompact K) (hK₀ : K ⊆ Ici 0) {x : ι → ℝ} (hx : 0 ≤ x)
    {W : Set (ι → ℝ)} (hW : W ∈ 𝓝[Ici 0] x) :
    L '' W ∈ 𝓝[L '' K] (L x) :=
  image_mem_nhdsWithin_linearMap_nonneg L hK hK₀ hx hW

assert_no_sorry LeanGeometry.image_mem_nhdsWithin_linearMap_nonneg

example {A : Type*} [TopologicalSpace A] {f : A → E}
    {U : Set A} (hf : TauCeti.IsConvexChart f U) {S : Set F} (ho : IsOpen S) (hc : Convex ℝ S) :
    TauCeti.IsConvexChart (Prod.map id f) (S ×ˢ U) :=
  isConvexChart_id_prod hf ho hc

assert_no_sorry LeanGeometry.isConvexChart_id_prod

example (α : ι → E) {r : ℝ} (hr : 0 < r) :
    TauCeti.IsConvexChart (fun z : ι → ℂ ↦ ∑ i, ‖z i‖ ^ 2 • α i) (ball 0 r) :=
  isConvexChart_weightedNormSq_ball α hr

assert_no_sorry LeanGeometry.isConvexChart_weightedNormSq_ball

example (α : ι → E) (y : F) {r : ℝ} (hr : 0 < r) :
    TauCeti.IsConvexChart (fun p : F × (ι → ℂ) ↦ (p.1, ∑ i, ‖p.2 i‖ ^ 2 • α i))
      (ball (y, 0) r) :=
  isConvexChart_momentModel_ball α y hr

assert_no_sorry LeanGeometry.isConvexChart_momentModel_ball

example (α : ι → E) {W : Set (F × (ι → ℂ))} (hW : W ∈ 𝓝 0) :
    ∃ U ⊆ W, 0 ∈ U ∧ TauCeti.IsConvexChart
      (fun p : F × (ι → ℂ) ↦ (p.1, ∑ i, ‖p.2 i‖ ^ 2 • α i)) U :=
  exists_isConvexChart_momentModel α hW

assert_no_sorry LeanGeometry.exists_isConvexChart_momentModel

-- A linear component can have zero and opposite weights. Its fiber in a
-- small chart is connected provided the chosen value occurs there.
example (α : ι → E) (L : F × E →ₗ[ℝ] ℝ) {W : Set (F × (ι → ℂ))} (hW : W ∈ 𝓝 0) :
    ∃ U ⊆ W, 0 ∈ U ∧ IsOpen U ∧ IsConnected
      (U ∩ {p | L (p.1, ∑ i, ‖p.2 i‖ ^ 2 • α i) = 0}) := by
  obtain ⟨U, hUW, h₀, hc⟩ := exists_isConvexChart_momentModel α hW
  let μ := fun p : F × (ι → ℂ) ↦ (p.1, ∑ i, ‖p.2 i‖ ^ 2 • α i)
  have hz : μ 0 = 0 := by simp [μ]
  have he : U ∩ {p | L (μ p) = 0} = U ∩ μ ⁻¹' (μ '' U ∩ L ⁻¹' {0}) :=
    Set.ext fun p ↦ ⟨fun hp ↦ ⟨hp.1, mem_image_of_mem _ hp.1, hp.2⟩, fun hp ↦ ⟨hp.1, hp.2.2⟩⟩
  refine ⟨U, hUW, h₀, hc.isOpen, ⟨0, h₀, show L (μ 0) = 0 by rw [hz, map_zero]⟩, ?_⟩
  change IsPreconnected (U ∩ {p | L (μ p) = 0})
  rw [he]
  exact hc.isPreconnected_inter_preimage
    (hc.convex_image.inter ((convex_singleton _).linear_preimage L)).isPreconnected inter_subset_left
