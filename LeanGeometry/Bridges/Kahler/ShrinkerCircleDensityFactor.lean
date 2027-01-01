module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranch

/-! # Descent of a continuous multiplier across the branch locus -/

public section

namespace LeanGeometry

open Filter Set
open scoped Topology

/-- A continuous multiplier descends through an open projection when the common
factor is nonzero on a dense set. No division is needed on its zero set. -/
theorem exists_continuousOn_factor_of_isOpenMap
    {E Q : Type*} [TopologicalSpace E] [TopologicalSpace Q]
    {U : Set E} {π : E → Q} {f g : Q → ℝ} {k : E → ℝ}
    (hU : IsOpen U) (hπ : ContinuousOn π U) (ho : IsOpenMap (U.domRestrict π))
    (hk : ContinuousOn k U) (hm : ∀ x ∈ U, g (π x) = k x * f (π x))
    (hd : U ⊆ closure {x | f (π x) ≠ 0}) :
    ∃ K : Q → ℝ, ContinuousOn K (π '' U) ∧ ∀ x ∈ U, K (π x) = k x := by
  have hf : Function.FactorsThrough (U.domRestrict k) (U.domRestrict π) := by
    intro x y hxy
    change π x = π y at hxy
    change k x = k y
    by_contra hne
    obtain ⟨s, t, hs, ht, hst⟩ := t2_separation_nhds hne
    have ht' : U.domRestrict π '' (U.domRestrict k ⁻¹' t) ∈ 𝓝 (π x) := by
      rw [hxy]
      exact ho.image_mem_nhds (x := y) (hk.domRestrict.continuousAt ht)
    obtain ⟨a, ⟨ha, has, b, hbt, hba⟩, hfa⟩ := mem_closure_iff_nhds.mp (hd x.property) _
      (inter_mem (hU.mem_nhds x.property) (inter_mem
        (hk.continuousAt (hU.mem_nhds x.property) hs)
        (hπ.continuousAt (hU.mem_nhds x.property) ht')))
    change π b = π a at hba
    have he : k a = k b := by
      apply mul_right_cancel₀ (show f (π a) ≠ 0 from hfa)
      rw [← hm a ha, ← hba, hm b b.property]
    apply Set.disjoint_left.mp hst (show k a ∈ s from has)
    rw [he]
    exact hbt
  let K := Function.extend (U.domRestrict π) (U.domRestrict k) (fun _ ↦ 0)
  refine ⟨K, ?_, fun x hx ↦ hf.extend_apply _ ⟨x, hx⟩⟩
  have hc : Continuous (K ∘ U.domRestrict π) := by
    rw [show K ∘ U.domRestrict π = U.domRestrict k from
      funext (hf.extend_apply (fun _ ↦ 0))]
    exact hk.domRestrict
  rintro _ ⟨x, hx, rfl⟩
  let a : U := ⟨x, hx⟩
  apply ContinuousAt.continuousWithinAt
  change Tendsto K (𝓝 (U.domRestrict π a)) _
  rw [← ho.map_nhds_eq (x := a) hπ.domRestrict.continuousAt, tendsto_map'_iff]
  exact hc.continuousAt

namespace Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (n - 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

/-- A multiplier on any open part of a transverse chart descends to its image,
including the orbits where the common factor vanishes. -/
theorem exists_continuousOn_factor_proj {U : Set E} {f g : Q → ℝ} {k : E → ℝ}
    (hU : IsOpen U) (hu : U ⊆ C.U) (hk : ContinuousOn k U)
    (hm : ∀ z ∈ U, g (C.proj z) = k z * f (C.proj z))
    (hd : U ⊆ closure {z | f (C.proj z) ≠ 0}) :
    ∃ K : Q → ℝ, ContinuousOn K (C.proj '' U) ∧ ∀ z ∈ U, K (C.proj z) = k z :=
  exists_continuousOn_factor_of_isOpenMap hU (C.continuousOn_proj.mono hu)
    (C.isOpenMap_proj.comp (hU.isOpenMap_inclusion hu)) hk hm hd

end Kahler.IsPositiveForm.CircleQuotientChart
end LeanGeometry
