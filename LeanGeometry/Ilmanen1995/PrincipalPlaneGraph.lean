module

public import LeanGeometry.Ilmanen1995.PlaneTransverseGraphs
import all LeanGeometry.Ilmanen1995.PlaneTransverseGraphs
import all LeanGeometry.Ilmanen1995.ShrinkerChartClassical
import LeanGeometry.Ilmanen1995.MaterialSecondFundamental
import Mathlib.Tactic.FinCases

/-! # Tangent coordinates with a maximizing normal curvature direction

Choose the first coordinate before taking the local inverse. The Hessian
of the inverse contributes only a tangent vector, so the first diagonal
entry of the ambient graph realizes the intrinsic maximum even in higher
codimension.
-/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff Topology
local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "a₁" => ((1, 0) : P)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → P)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem first_plane_direction {L : P →L[ℝ] E} (hi : Injective L)
    {v : P} (hv : ‖L v‖ = 1) :
    ∃ e : Fin 2 → E, Orthonormal ℝ e ∧ planeLift e a₁ = L v ∧
      Injective ((planeCoords e).comp L) ∧ ∀ u, planeLift e (planeCoords e (L u)) = L u := by
  let T := LinearMap.range L.toLinearMap
  let A := LinearEquiv.ofInjective L.toLinearMap hi
  let f : Fin 2 → T := fun _ ↦ A v
  let S : Set (Fin 2) := {0}
  have hOn : Orthonormal ℝ (S.domRestrict f) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext ((mem_singleton_iff.mp i.property).trans
      (mem_singleton_iff.mp j.property).symm)
    rw [ite_eq_left hij]
    change ⟪L v, L v⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hDim : Module.finrank ℝ T = Fintype.card (Fin 2) :=
    A.finrank_eq.symm.trans (Module.finrank_eq_card_basis (Module.Basis.finTwoProd ℝ))
  obtain ⟨d, hd⟩ := hOn.exists_orthonormalBasis_extension_of_card_eq hDim
  let e : Fin 2 → E := fun i ↦ d i
  have he : Orthonormal ℝ e := d.orthonormal
  have hmem (x : P) : planeLift e x ∈ T := by
    rw [planeLift_apply]
    exact T.add_mem (T.smul_mem _ (d 0).property) (T.smul_mem _ (d 1).property)
  have hsur : Surjective ((planeCoords e).comp L).toLinearMap := by
    intro x
    obtain ⟨u, hu⟩ := hmem x
    change L u = planeLift e x at hu
    exact ⟨u, (congrArg (planeCoords e) hu).trans (planeCoords_planeLift he x)⟩
  have hinj := LinearMap.injective_iff_surjective.mpr hsur
  refine ⟨e, he, ?_, hinj, ?_⟩
  · change planeLift e (frame 0) = L v
    rw [planeLift_frame]
    exact congrArg Subtype.val (hd 0 (mem_singleton 0))
  · intro u
    obtain ⟨w, hw⟩ := hmem (planeCoords e (L u))
    change L w = planeLift e (planeCoords e (L u)) at hw
    have heq : w = u := hinj ((congrArg (planeCoords e) hw).trans (planeCoords_planeLift he _))
    exact hw.symm.trans (congrArg L heq)

private theorem first_plane_hessian {G : P → E} {φ : P → P} {e : Fin 2 → E} {Ω : Set P}
    {z : P} (hφ : ContDiffAt ℝ 2 φ z) (hG : ContDiffAt ℝ 2 G (φ z))
    (hg : IsPlaneShrinkerGraphOn e (G ∘ φ) Ω) (ho : IsOpen Ω) (hz : z ∈ Ω)
    (hl : ∀ v, planeLift e (planeCoords e (D G (φ z) v)) = D G (φ z) v) :
    D (D (G ∘ φ)) z a₁ a₁ =
      chartNormalHessian G (φ z) frame (D φ z a₁) (D φ z a₁) := by
  let T := LinearMap.range (D G (φ z)).toLinearMap
  let b := D (D (G ∘ φ)) z a₁ a₁
  have ho' : b ∈ Tᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨w, rfl⟩
    change ⟪D G (φ z) w, b⟫_ℝ = 0
    rw [← hl w, planeLift_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hp : planeCoords e b = 0 := hg.planeCoords_hessian ho hz a₁ a₁
    rw [show ⟪e 0, b⟫_ℝ = 0 from congrArg Prod.fst hp,
      show ⟪e 1, b⟫_ℝ = 0 from congrArg Prod.snd hp, mul_zero, mul_zero, add_zero]
  change b = _
  rw [← Submodule.starProjection_eq_self_iff.mpr ho']
  unfold b
  simp only [chartNormalHessian, span_frame_eq_range, fderiv₂_chart_comp hφ hG, map_add]
  have hm : D G (φ z) (D (D φ) z a₁ a₁) ∈ T := ⟨_, rfl⟩
  rw [T.starProjection_orthogonal_apply_eq_zero hm, zero_add]

variable [MeasurableSpace E] {Z : Measure (SurfaceVarifoldPoint E)} {U₀ : Set E} {q : E}

/-- In arbitrary codimension, a horizontal graph with the first axis in
a maximizing direction can be taken on an initial ball of positive radius. -/
public theorem HasUnitSmoothShrinkerGraphAt.exists_principal_plane_graph
    (hx : HasUnitSmoothShrinkerGraphAt Z U₀ q) :
    ∃ (e : Fin 2 → E) (F : P → E) (r : ℝ), 0 < r ∧
      let z := planeCoords e q
      F z = q ∧ D F z = planeLift e ∧ IsPlaneShrinkerGraphOn e F (ball z r) ∧
      F '' ball z r ⊆ (surfaceVarifoldMass Z).support ∧
      ‖D (D F) z a₁ a₁‖ = supportMaxNormalCurvature (surfaceVarifoldMass Z).support q := by
  obtain ⟨U, π, V, G, _, h, hp, _, _, _, _, hG, hres, _⟩ := hx
  obtain ⟨ha, hGa⟩ := h.regular.1 q hp
  have hi := (h.regular.2.2 _ ha).2.2.1
  obtain ⟨v, hv, hmax⟩ := (chartMaxNormalCurvature_spec hi).1
  obtain ⟨e, he, hfirst, hinj, hl⟩ := first_plane_direction hi (v := v) hv
  obtain ⟨_, Ω, φ, _, _, ho, hz, hφz, hφ, _, hg, him⟩ :=
    reparam_plane_graph e he h hp hG hres hinj
  let z := planeCoords e q
  have heq : φ z = π q := hφz
  have hφ' := hφ.contDiffAt (ho.mem_nhds hz)
  have hG₂ : ContDiffOn ℝ 2 G V := hG.of_le (by simp)
  have hG' : ContDiffAt ℝ 2 G (φ z) := hG₂.contDiffAt (h.2.1.mem_nhds (heq.symm ▸ ha))
  have hd (w) : D (G ∘ φ) z w = D G (π q) (D φ z w) := by
    rw [fderiv_comp z (hG'.differentiableAt (by norm_num)) (hφ'.differentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply, heq]
  have hf : D (G ∘ φ) z = planeLift e := by
    apply ContinuousLinearMap.ext
    intro w
    have hh := hg.planeCoords_fderiv ho hz w
    rw [hd w] at hh
    rw [hd w]
    exact (hl _).symm.trans (congrArg (planeLift e) hh)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  refine ⟨e, G ∘ φ, r, hr, (congrArg G heq).trans hGa, hf, hg.mono hsub,
    (image_mono hsub).trans him, ?_⟩
  have hv' : D φ z a₁ = v := hi ((hd a₁).symm.trans ((DFunLike.congr_fun hf a₁).trans hfirst))
  have hh := first_plane_hessian (z := z) hφ' hG' hg ho hz (by rw [heq]; exact hl)
  rw [hv', heq] at hh
  exact (congrArg norm hh).trans (hmax.trans (h.supportMaxNormalCurvature_eq hG₂ hp).symm)

end LeanGeometry.Ilmanen1995
