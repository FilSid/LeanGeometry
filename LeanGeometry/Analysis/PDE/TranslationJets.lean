module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Spatial jets from smooth dependence on translations

On a compact time interval a spatial translate can be viewed as a continuous
time curve. Smooth dependence in the uniform norm at zero shift gives all
spatial derivatives and joint continuity, including the time endpoints.
-/

public section

namespace LeanGeometry
open Set Filter
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}
local notation "J" => Icc (0 : ℝ) T

private theorem jet_continuous [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {X : Type*} [TopologicalSpace X] {x : X} {k : ℕ} {f : X → E [×k]→L[ℝ] F}
    (h : ∀ m, ContinuousAt (fun y ↦ f y m) x) : ContinuousAt f x := by
  have hfin (n : ℕ) : FiniteDimensional ℝ (E [×n]→L[ℝ] F) := by
    induction n with
    | zero =>
      let L := continuousMultilinearCurryFin0 ℝ E F
      exact FiniteDimensional.of_injective L.toLinearEquiv.toLinearMap L.injective
    | succ n ih =>
      let : FiniteDimensional ℝ (E [×n]→L[ℝ] F) := ih
      let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ E) F
      exact FiniteDimensional.of_injective L.toLinearEquiv.toLinearMap L.injective
  let : FiniteDimensional ℝ (E [×k]→L[ℝ] F) := hfin k
  let A : (E [×k]→L[ℝ] F) →ₗ[ℝ] ((Fin k → E) → F) :=
    { toFun := fun a ↦ ⇑a, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have ha : Function.Injective A := by
    intro a b hab
    ext m
    exact congrFun hab m
  have he := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr ha)
  exact he.isEmbedding.isInducing.continuousAt_iff.mpr (continuousAt_pi.mpr h)

/-- A smooth parameterization of the translated time curve in a neighborhood
of zero shift yields all the spatial jets in the evolution bootstrap.
The neighborhood can depend on the spatial point. -/
theorem spatial_jets_of_translations [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {U : Set E} {u : E × ℝ → F}
    (h : ∀ x ∈ U, ∃ G : E → C(↥J, F), ContDiffAt ℝ ∞ G 0 ∧
      ∀ᶠ a in 𝓝 0, ∀ t : ↥J, G a t = u (x + a, t.val)) :
    (∀ p ∈ U ×ˢ J, ContDiffAt ℝ ∞ (fun y ↦ u (y, p.2)) p.1) ∧
      ∀ k, ContinuousOn (fun p : E × ℝ ↦ iteratedFDeriv ℝ k (fun y ↦ u (y, p.2)) p.1)
        (U ×ˢ J) := by
  have lift (x : E) (hx : x ∈ U) : ∃ H : E → C(↥J, F), ContDiffAt ℝ ∞ H x ∧
      ∀ᶠ y in 𝓝 x, ∀ t : ↥J, H y t = u (y, t.val) := by
    obtain ⟨G, hg, he⟩ := h x hx
    have hd : ContDiffAt ℝ ∞ (fun y ↦ y - x) x := contDiffAt_id.sub contDiffAt_const
    have ht : Tendsto (fun y ↦ y - x) (𝓝 x) (𝓝 0) := by
      simpa only [sub_self] using hd.continuousAt.tendsto
    refine ⟨fun y ↦ G (y - x), ?_, ?_⟩
    · have hg' : ContDiffAt ℝ ∞ G (x - x) := by rwa [sub_self]
      exact hg'.comp (f := fun y ↦ y - x) x hd
    · filter_upwards [ht.eventually he] with y hy t
      simpa only [add_sub_cancel] using hy t
  constructor
  · intro p hp
    obtain ⟨H, hh, he⟩ := lift p.1 hp.1
    let t : ↥J := ⟨p.2, hp.2⟩
    have hL := (ContinuousMap.evalCLM ℝ (M := F) t).contDiff.contDiffAt.comp p.1 hh
    exact hL.congr_of_eventuallyEq (he.mono fun _ hy ↦ (hy t).symm)
  · intro k
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    intro p
    obtain ⟨H, hh, he⟩ := lift p.val.1 p.property.1
    have hk : (k : WithTop ℕ∞) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)
    let t (q : ↥(U ×ˢ J)) : ↥J := ⟨q.val.2, q.property.2⟩
    have ht : Continuous t := continuous_subtype_val.snd.subtype_mk _
    have hx : ContinuousAt (fun q : ↥(U ×ˢ J) ↦ q.val.1) p := continuous_subtype_val.fst.continuousAt
    apply jet_continuous
    intro m
    let B := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) C(↥J, F) m
    have hc := B.continuous.continuousAt.comp (x := p)
      ((hh.continuousAt_iteratedFDeriv hk.le).comp (x := p) hx)
    apply (hc.eval ht.continuousAt).congr
    filter_upwards [hx.eventually ((hh.of_le hk.le).eventually hk.ne),
      hx.eventually (eventually_eventually_nhds.mpr he)] with q hq hq'
    let L := ContinuousMap.evalCLM ℝ (M := F) (t q)
    have ha : (fun y ↦ u (y, q.val.2)) =ᶠ[𝓝 q.val.1] L ∘ H :=
      hq'.mono fun _ hy ↦ (hy (t q)).symm
    change _ = iteratedFDeriv ℝ k (fun y ↦ u (y, q.val.2)) q.val.1 m
    rw [(ha.iteratedFDeriv ℝ k).eq_of_nhds, L.iteratedFDeriv_comp_left hq le_rfl]
    rfl


variable {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

open scoped NNReal

/-- A reference inverse turns the error in the linearization into a contraction. -/
private theorem invertible_of_contraction (D : Z ≃L[ℝ] Y) (A : Z →L[ℝ] Y)
    {ρ : ℝ≥0} (hr : ρ < 1) (h : ∀ z, ‖D.symm (A z) - z‖ ≤ ρ * ‖z‖) :
    A.IsInvertible := by
  let B : Z →L[ℝ] Z := D.symm.toContinuousLinearMap.comp A - ContinuousLinearMap.id ℝ Z
  let G (y : Y) (z : Z) := D.symm y - B z
  have hc (y : Y) : ContractingWith ρ (G y) := by
    refine ⟨hr, LipschitzWith.of_dist_le_mul ?_⟩
    intro z w
    rw [dist_eq_norm, dist_eq_norm, show G y z - G y w = -(B (z - w)) by
      unfold G
      rw [map_sub]
      abel, norm_neg]
    exact h (z - w)
  have he (y : Y) (z : Z) : Function.IsFixedPt (G y) z ↔ A z = y := by
    change D.symm y - (D.symm (A z) - z) = z ↔ _
    rw [← sub_add, add_eq_right, sub_eq_zero, D.symm.injective.eq_iff, eq_comm]
  have hi : Function.Injective A := by
    intro z w hzw
    exact (hc (A w)).fixedPoint_unique' ((he _ _).mpr hzw) ((he _ _).mpr rfl)
  have hs : Function.Surjective A := fun y ↦
    ⟨_, (he _ _).mp (hc y).fixedPoint_isFixedPt⟩
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs), rfl⟩

/-- Parameter trick for spatial translations. A continuous family of
translated solutions is identified with the smooth implicit branch.
The derivative in the unknown is allowed a strict relative perturbation
of the reference isomorphism `D`. -/
theorem spatial_jets_of_implicit_translations [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {U : Set E} {u : E × ℝ → F} (D : Z ≃L[ℝ] Y)
    (h : ∀ x ∈ U, ∃ (g : E → Z) (Φ : E × Z → Y) (L : Z →L[ℝ] C(↥J, F)) (ρ : ℝ≥0),
      ContinuousAt g 0 ∧ ContDiffAt ℝ ∞ Φ (0, g 0) ∧ ρ < 1 ∧
      (∀ z, ‖D.symm (fderiv ℝ Φ (0, g 0) (0, z)) - z‖ ≤ ρ * ‖z‖) ∧
      ∀ᶠ a in 𝓝 0, Φ (a, g a) = Φ (0, g 0) ∧ ∀ t : ↥J, L (g a) t = u (x + a, t.val)) :
    (∀ p ∈ U ×ˢ J, ContDiffAt ℝ ∞ (fun y ↦ u (y, p.2)) p.1) ∧
      ∀ k, ContinuousOn (fun p : E × ℝ ↦ iteratedFDeriv ℝ k (fun y ↦ u (y, p.2)) p.1)
        (U ×ˢ J) := by
  let := FiniteDimensional.completeSpace ℝ E
  apply spatial_jets_of_translations
  intro x hx
  obtain ⟨g, Φ, L, ρ, hg, hΦ, hr, hd, he⟩ := h x hx
  let A := (fderiv ℝ Φ (0, g 0)).comp (ContinuousLinearMap.inr ℝ E Z)
  have hi : A.IsInvertible := invertible_of_contraction D A hr hd
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have ht : Tendsto (fun a ↦ (a, g a)) (𝓝 0) (𝓝 (0, g 0)) :=
    (continuousAt_id.prodMk hg).tendsto
  have hu := ht.eventually (hΦ.eventually_apply_eq_iff_implicitFunction hn hi)
  refine ⟨L ∘ hΦ.implicitFunction hn hi,
    L.contDiff.contDiffAt.comp 0 (hΦ.contDiffAt_implicitFunction hn hi), ?_⟩
  filter_upwards [he, hu] with a ha huniq t
  have hga : hΦ.implicitFunction hn hi a = g a := huniq.mp ha.1
  rw [Function.comp_apply, hga]
  exact ha.2 t

end LeanGeometry
