module

public import LeanGeometry.Ilmanen1995.PlaneGraph
public import LeanGeometry.Ilmanen1995.SupportNormalCurvature
public import LeanGeometry.Ilmanen1995.QuantitativeComponentGraphs
import all LeanGeometry.Ilmanen1995.ShrinkerChartClassical
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.Linarith

/-! # Continuing graphical coordinates through limits of small-slope patches -/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff Topology

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → P)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : Fin 2 → E) {S : Set E} {p : E} {z : P}

/-- Points where every strong tangent projects with inverse norm at most two. -/
@[expose] public def planeTransversePoints (S : Set E) : Set E :=
  {x ∈ S | ∀ Q : SurfacePlane E, HasStrongSurfaceTangent S x Q →
    ∀ v : E, Q.val v = v → ‖v‖ ≤ 2 * ‖planeCoords e v‖}

/-- A small-slope graph lying in a support controls its strong tangent planes. -/
public theorem IsPlaneShrinkerGraphOn.mem_transverse {U : Set P} {F : P → E}
    (hg : IsPlaneShrinkerGraphOn e F U) (ho : IsOpen U) (hi : F '' U ⊆ S)
    (hz : z ∈ U) (hs : ‖D F z‖ ≤ 2) :
    F z ∈ planeTransversePoints e S := by
  have hchart : IsProjectedSurfaceChart (F '' U) univ (planeCoords e) U F :=
    ⟨isOpen_univ, ho, (inter_univ _).symm, hg.2.2.1, hg.2.1.of_le (by norm_num)⟩
  refine ⟨hi (mem_image_of_mem _ hz), ?_⟩
  intro Q hQ v hv
  rw [(hchart.unique_strong_tangent hz Q).mp (hQ.mono hi)] at hv
  change (Submodule.span ℝ (range fun i ↦ D F z (frame i))).starProjection v = v at hv
  rw [Submodule.starProjection_eq_self_iff, span_frame_eq_range] at hv
  obtain ⟨w, hw⟩ := hv
  change D F z w = v at hw
  rw [← hw, hg.planeCoords_fderiv ho hz]
  exact ((D F z).le_opNorm w).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))

private theorem injective_planeCoords_comp_of_closure {U : Set E} {V : Set P}
    {π : E →L[ℝ] P} {G : P → E} (h : IsProjectedSurfaceChart S U π V G)
    (hp : p ∈ S ∩ U) (ht : p ∈ closure (planeTransversePoints e S)) :
    Injective ((planeCoords e).comp (D G (π p))) := by
  have hm := (h.regular.1 p hp).1
  have hbound (v : P) : ‖D G (π p) v‖ ≤ 2 * ‖planeCoords e (D G (π p) v)‖ := by
    have hc : ContinuousAt (fun x ↦ D G (π x) v) p :=
      (((h.2.2.2.2.continuousOn_fderiv_of_isOpen h.2.1 le_rfl).continuousAt
        (h.2.1.mem_nhds hm)).comp π.continuous.continuousAt).clm_apply continuousAt_const
    have hcl : p ∈ closure (planeTransversePoints e S ∩ U) :=
      h.1.closure_inter ⟨ht, hp.2⟩
    refine ContinuousWithinAt.closure_le hcl hc.norm.continuousWithinAt
      (continuousAt_const.mul ((planeCoords e).continuous.continuousAt.comp hc).norm).continuousWithinAt ?_
    rintro x ⟨⟨hx, hQ⟩, hxU⟩
    obtain ⟨hxV, he⟩ := h.regular.1 x ⟨hx, hxU⟩
    have ht' := h.strong_tangent hxV
    apply hQ (chartSurfacePlane G (π x) (h.regular.2.2 _ hxV).2.2.2)
    · exact (congrArg (fun y ↦ HasStrongSurfaceTangent S y
        (chartSurfacePlane G (π x) (h.regular.2.2 _ hxV).2.2.2)) he).mp ht'
    change (Submodule.span ℝ (range fun i ↦ D G (π x) (frame i))).starProjection _ = _
    rw [Submodule.starProjection_eq_self_iff, span_frame_eq_range]
    exact ⟨v, rfl⟩
  intro v w hvw
  have hh := hbound (v-w)
  change planeCoords e (D G (π p) v) = planeCoords e (D G (π p) w) at hvw
  rw [map_sub, map_sub, hvw, sub_self, norm_zero, mul_zero] at hh
  exact (h.regular.2.2 _ hm).2.2.1 (sub_eq_zero.mp (norm_le_zero_iff.mp hh))

/-- The local inverse in prescribed orthogonal coordinates. The parameter
change is retained for transfer of the principal normal curvature. -/
theorem reparam_plane_graph {U : Set E} {V : Set P} {π : E →L[ℝ] P} {G : P → E}
    (he : Orthonormal ℝ e) (h : IsProjectedSurfaceChart S U π V G)
    (hp : p ∈ S ∩ U) (hG : ContDiffOn ℝ ∞ G V)
    (hres : ∀ a ∈ V, chartShrinkerResidual 1 G frame 0 a = 0)
    (hi : Injective ((planeCoords e).comp (D G (π p)))) :
    ∃ (B : Set E) (Ω : Set P) (φ : P → P),
      B ∈ 𝓝 p ∧ InjOn (planeCoords e) (S ∩ B) ∧
      IsOpen Ω ∧ planeCoords e p ∈ Ω ∧ φ (planeCoords e p) = π p ∧
      ContDiffOn ℝ 2 φ Ω ∧ (∀ y ∈ Ω, Bijective (D φ y)) ∧
      IsPlaneShrinkerGraphOn e (G ∘ φ) Ω ∧ (G ∘ φ) '' Ω ⊆ S := by
  obtain ⟨ha, hGa⟩ := h.regular.1 p hp
  let a := π p
  let ψ := planeCoords e ∘ G
  let L : P ≃L[ℝ] P := LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofBijective ((planeCoords e).comp (D G a)).toLinearMap
      ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩)
  have hG₂ : ContDiffOn ℝ 2 G V := hG.of_le (by simp)
  have hψ : ContDiffAt ℝ 2 ψ a :=
    (planeCoords e).contDiff.contDiffAt.comp a (hG₂.contDiffAt (h.2.1.mem_nhds ha))
  have hf : HasFDerivAt ψ (L : P →L[ℝ] P) a :=
    (planeCoords e).hasFDerivAt.comp a
      ((hG₂.contDiffAt (h.2.1.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let H := hψ.toOpenPartialHomeomorph ψ hf hn
  let φ := hψ.localInverse hf hn
  have hφ : ContDiffAt ℝ 2 φ (ψ a) := hψ.to_localInverse hf hn
  have hφa : φ (ψ a) = a := hψ.localInverse_apply_image hf hn
  have hsrc : a ∈ H.source := hψ.mem_toOpenPartialHomeomorph_source hf hn
  have htarget : ψ a ∈ H.target := H.map_source hsrc
  let B := U ∩ π ⁻¹' H.source
  have hB : B ∈ 𝓝 p := inter_mem (h.1.mem_nhds hp.2)
    (π.continuous.continuousAt.preimage_mem_nhds (H.open_source.mem_nhds hsrc))
  have hBi : InjOn (planeCoords e) (S ∩ B) := by
    intro x hx y hy he
    have hx' := (h.regular.1 x ⟨hx.1, hx.2.1⟩).2
    have hy' := (h.regular.1 y ⟨hy.1, hy.2.1⟩).2
    have hxy : π x = π y := by
      apply H.injOn hx.2.2 hy.2.2
      change planeCoords e (G (π x)) = planeCoords e (G (π y))
      rwa [hx', hy']
    exact hx'.symm.trans ((congrArg G hxy).trans hy')
  have hEv : ∀ᶠ y in 𝓝 (ψ a), y ∈ H.target ∧ φ y ∈ V ∧ ContDiffAt ℝ 2 φ y :=
    Eventually.and (H.open_target.mem_nhds htarget)
      (Eventually.and (hφ.continuousAt.preimage_mem_nhds (h.2.1.mem_nhds (by rw [hφa]; exact ha)))
        (hφ.eventually (by simp)))
  obtain ⟨Ω, hΩ, ho, hm⟩ := _root_.mem_nhds_iff.mp hEv
  have hmaps : MapsTo φ Ω V := fun _ hy ↦ (hΩ hy).2.1
  have hφ' : ContDiffOn ℝ 2 φ Ω := fun _ hy ↦ (hΩ hy).2.2.contDiffWithinAt
  have hright (y) (hy : y ∈ Ω) : ψ (φ y) = y := H.right_inv (hΩ hy).1
  have hbij (y) (hy : y ∈ Ω) : Bijective (D φ y) := by
    have hψ' : DifferentiableAt ℝ ψ (φ y) :=
      ((planeCoords e).contDiff.contDiffAt.comp (φ y)
        (hG₂.contDiffAt (h.2.1.mem_nhds (hmaps hy)))).differentiableAt (by simp)
    have hder := hψ'.hasFDerivAt.comp y ((hΩ hy).2.2.differentiableAt (by simp)).hasFDerivAt
    have hid : HasFDerivAt (ψ ∘ φ) (ContinuousLinearMap.id ℝ P) y :=
      (hasFDerivAt_id y).congr_of_eventuallyEq
        (Eventually.mono (ho.mem_nhds hy) hright)
    have hleft : LeftInverse (D ψ (φ y)) (D φ y) :=
      fun v ↦ DFunLike.congr_fun (hder.unique hid) v
    exact ⟨hleft.injective, LinearMap.injective_iff_surjective.mp
      (show Injective (D φ y).toLinearMap from hleft.injective)⟩
  have hpa : ψ a = planeCoords e p := by simp only [ψ, comp_apply, a, hGa]
  refine ⟨B, Ω, φ, hB, hBi, ho, hpa ▸ hm, ?_, hφ', hbij,
    ⟨he, hG₂.comp hφ' hmaps, hright, ?_⟩, ?_⟩
  · rw [← hpa]
    exact hφa
  · intro y hy
    rw [chartShrinkerResidual_comp 1 ((hΩ hy).2.2)
      (hG₂.contDiffAt (h.2.1.mem_nhds (hmaps hy))) (hbij y hy)
      (h.regular.2.2 _ (hmaps hy)).2.2.1]
    exact hres _ (hmaps hy)
  · rintro _ ⟨y, hy, rfl⟩
    exact (h.regular.2.2 _ (hmaps hy)).1.1

variable [MeasurableSpace E]

/-- At a limit of transverse points the same plane is still a valid
coordinate plane, with the projection injective on the local support. -/
public theorem HasUnitSmoothShrinkerGraphAt.transverse_plane_graph
    {Z : Measure (SurfaceVarifoldPoint E)} {U₀ : Set E}
    (hx : HasUnitSmoothShrinkerGraphAt Z U₀ p) (he : Orthonormal ℝ e)
    (ht : p ∈ closure (planeTransversePoints e (surfaceVarifoldMass Z).support)) :
    ∃ (B : Set E) (Ω : Set P) (F : P → E),
      B ∈ 𝓝 p ∧ InjOn (planeCoords e) ((surfaceVarifoldMass Z).support ∩ B) ∧
      IsOpen Ω ∧ planeCoords e p ∈ Ω ∧ F (planeCoords e p) = p ∧
      IsPlaneShrinkerGraphOn e F Ω ∧ F '' Ω ⊆ (surfaceVarifoldMass Z).support := by
  obtain ⟨U, π, V, G, _, h, hp, _, _, _, _, hG, hres, _⟩ := hx
  obtain ⟨B, Ω, φ, hb, hi, ho, hm, hφ, _, _, hg, him⟩ :=
    reparam_plane_graph e he h hp hG hres (injective_planeCoords_comp_of_closure e h hp ht)
  refine ⟨B, Ω, G ∘ φ, hb, hi, ho, hm, ?_, hg, him⟩
  rw [comp_apply, hφ]
  exact (h.regular.1 p hp).2

end LeanGeometry.Ilmanen1995
