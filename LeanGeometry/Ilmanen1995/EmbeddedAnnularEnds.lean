module

public import LeanGeometry.Ilmanen1995.EmbeddedPointRemoval
public import LeanGeometry.Ilmanen1995.LocalWeakShrinkerMonotonicity
public import LeanGeometry.Ilmanen1995.QuantitativeComponentGraphs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Annular-end isolation, maximum principle, and end uniqueness at `q ∈ Q`

Supports **Ilmanen (1995), Theorem 2, Step 2** (pp. 25–28) by providing
self-contained, complete lemmas for:

1. **Isolation of `q ∈ Q`**: Choosing a small radius `r₁ > 0` with
   `ball q (2 * r₁) ∩ Q ⊆ {q}`, `(‖q‖ + 2 * r₁) * (2 * r₁) < 1`, `r₁ ≤ 1`,
   and arbitrarily small `Λ (ball q (2 * r₁) \ {q})`.
2. **Transverse intersection & uniqueness of smooth ends through `q`**:
   Two `HasUnitSmoothShrinkerGraphAt` surfaces in `dim E = 3` passing through
   the same point `q` cannot be disjoint on any punctured ball `ball q r₀ \ {q}`:
   - If their tangent planes differ, their normal vectors are linearly
     independent and `Ψ(x) = (g₁(x), g₂(x), ⟪x - q, v⟫)` is a local
     diffeomorphism at `q` by `HasStrictFDerivAt.toOpenPartialHomeomorph`,
     producing an intersection curve through `q`.
   - If their tangent planes agree, they are classical shrinker graphs over a
     common frame; on the preconnected punctured ball `ball y₀ δ₀ \ {y₀}`
     (`isPreconnected_puncturedBall_plane`), disjointness forces strict
     ordering `u₁ ≤ u₂` or `u₂ ≤ u₁`, contradicting
     `not_disjoint_punctured_of_ordered_unitSmoothShrinkerGraphs`.
3. **Barrier / maximum principle for compact components**: A nonempty subset
   `C ⊆ ball q (3 * r₁ / 8) \ {q}` whose closure lies in `C ∪ {q}` and where
   every `x ∈ C` has a smooth unit-density shrinker graph patch contained in
   `C` cannot exist when `(‖q‖ + r₁) * r₁ < 2`, by the Laplacian lower bound
   `shrinker_dist_sq_laplacian_lower`.
4. **Weak shrinker property on a separated component**: Given an open set
   `W_h ⊆ U` separating a closed subset `A_h` of `(surfaceVarifoldMass W).support ∩ U`
   from its complement, the rescaled restriction `V_h = m⁻¹ • W.restrict (Prod.fst ⁻¹' W_h)`
   satisfies `IsWeakStaticSurfaceShrinkerOn V_h U`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-! ## Part 1: Isolating an arbitrary concentration point `q ∈ Q` -/

section Isolation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]

omit [BorelSpace M] in
/-- From `HasCurvatureConcentrationSet` and `q ∈ Q`, choose `r₁ ∈ (0, 1]` such that
`ball q (2 * r₁) ∩ Q ⊆ {q}`, `(‖q‖ + 2 * r₁) * (2 * r₁) < 1`, and
`Λ (ball q (2 * r₁) \ {q}) < ENNReal.ofReal η`. -/
public theorem exists_isolating_radius_of_concentrationSet
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ]
    {N Q : Set E} {ε : ℝ} {B : ℝ → ℝ}
    (hQ : HasCurvatureConcentrationSet S Λ N Q ε B)
    {q : E} (hq : q ∈ Q) {η : ℝ} (hη : 0 < η) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ 1 ∧
      ball q (2 * r₁) ∩ Q ⊆ {q} ∧
      (‖q‖ + 2 * r₁) * (2 * r₁) < 1 ∧
      Λ (ball q (2 * r₁) \ {q}) < ENNReal.ofReal η := by
  have hdisc : IsDiscrete Q := hQ.2.2.2.2.1
  have hopen : ∃ U : Set E, IsOpen U ∧ q ∈ U ∧ U ∩ Q = {q} := by
    have hnhds : ({q} : Set E) ∈ 𝓝[Q] q := by
      have : DiscreteTopology Q := hdisc.to_subtype
      have ho : IsOpen ({(⟨q, hq⟩ : Q)} : Set Q) := isOpen_discrete _
      rw [isOpen_induced_iff] at ho
      obtain ⟨U, hU_open, hU_eq⟩ := ho
      have hqU : q ∈ U := by
        have : (⟨q, hq⟩ : Q) ∈ Subtype.val ⁻¹' U := by
          rw [hU_eq]; exact mem_singleton _
        exact this
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨U, hU_open.mem_nhds hqU, ?_⟩
      intro x ⟨hxU, hxQ⟩
      have : (⟨x, hxQ⟩ : Q) ∈ ({(⟨q, hq⟩ : Q)} : Set Q) := by
        rw [← hU_eq]; exact hxU
      exact congrArg Subtype.val (mem_singleton_iff.mp this)
    obtain ⟨U, hU_nhds, hU_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnhds
    obtain ⟨V, hV_sub, hV_open, hqV⟩ := _root_.mem_nhds_iff.mp hU_nhds
    refine ⟨V, hV_open, hqV, subset_antisymm ?_ ?_⟩
    · intro x hx
      exact hU_sub ⟨hV_sub hx.1, hx.2⟩
    · simp [hqV, hq]
  obtain ⟨U, hU_open, hqU, hUQ⟩ := hopen
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open q hqU
  have hlim : ∀ᶠ r : ℝ in 𝓝[>] 0, Λ (ball q r \ {q}) < ENNReal.ofReal η :=
    (tendsto_measure_puncturedBall_zero Λ q).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  have hprod : ∀ᶠ r : ℝ in 𝓝[>] 0, (‖q‖ + r) * r < 1 := by
    have hc : Continuous (fun r : ℝ ↦ (‖q‖ + r) * r) := by fun_prop
    have ht : Tendsto (fun r : ℝ ↦ (‖q‖ + r) * r) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ht.eventually (gt_mem_nhds zero_lt_one)
  have hrad : ∀ᶠ r : ℝ in 𝓝[>] 0, r < min δ 2 :=
    (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).eventually
      (gt_mem_nhds (lt_min hδ_pos (by norm_num)))
  obtain ⟨r, ⟨hr_Λ, hr_p, hr_lt⟩, hr_pos⟩ :=
    ((hlim.and (hprod.and hrad)).and self_mem_nhdsWithin).exists
  refine ⟨r / 2, half_pos hr_pos, by linarith [(lt_min_iff.mp hr_lt).2], ?_, ?_, ?_⟩
  · have h2 : 2 * (r / 2) = r := by ring
    rw [h2]
    intro x hx
    have hxU : x ∈ U := hδ_sub (ball_subset_ball (lt_min_iff.mp hr_lt).1.le hx.1)
    have : x ∈ U ∩ Q := ⟨hxU, hx.2⟩
    rwa [hUQ] at this
  · have h2 : 2 * (r / 2) = r := by ring
    rwa [h2]
  · have h2 : 2 * (r / 2) = r := by ring
    rwa [h2]

end Isolation

/-! ## Part 2: Transverse intersection and uniqueness of smooth ends through `q` -/

section EndUniqueness

omit [MeasurableSpace E] [BorelSpace E] in
/-- Given a 2-dimensional subspace (a `SurfacePlane E`) in a 3-dimensional inner
product space `E`, extend an orthonormal basis of the plane to an
`OrthonormalBasis (Fin 3) ℝ E` whose third vector `e 2` is orthogonal to the plane. -/
public theorem exists_orthonormalBasis_of_surfacePlane
    (hdim : Module.finrank ℝ E = 3) (Q : SurfacePlane E) :
    ∃ e : OrthonormalBasis (Fin 3) ℝ E, ∀ v : E, Q.val v = v → ⟪v, e 2⟫_ℝ = 0 := by
  obtain ⟨S, hS_dim, hS_proj⟩ := Q.property
  have hS_orth_dim : Module.finrank ℝ (Sᗮ) = 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal S
    omega
  obtain ⟨u, hu_mem, hu_norm⟩ : ∃ u ∈ Sᗮ, ‖u‖ = 1 := by
    have hne : (Sᗮ : Submodule ℝ E) ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hS_orth_dim
      omega
    obtain ⟨w, hw, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨‖w‖⁻¹ • w, Submodule.smul_mem _ _ hw, by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hwne)]⟩
  let bS : OrthonormalBasis (Fin 2) ℝ S := (stdOrthonormalBasis ℝ S).reindex (finCongr hS_dim)
  let b : Fin 3 → E := ![((bS 0 : S) : E), ((bS 1 : S) : E), u]
  have hb_orth : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · change ⟪((bS 0 : S) : E), ((bS 0 : S) : E)⟫_ℝ = 1
      have := orthonormal_iff_ite.mp bS.orthonormal 0 0
      simpa only [Submodule.coe_inner, ↓reduceIte] using this
    · change ⟪((bS 0 : S) : E), ((bS 1 : S) : E)⟫_ℝ = 0
      have := orthonormal_iff_ite.mp bS.orthonormal 0 1
      simpa only [Submodule.coe_inner, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte] using this
    · change ⟪((bS 0 : S) : E), u⟫_ℝ = 0
      exact (Submodule.mem_orthogonal S u).mp hu_mem _ (bS 0).property
    · change ⟪((bS 1 : S) : E), ((bS 0 : S) : E)⟫_ℝ = 0
      have := orthonormal_iff_ite.mp bS.orthonormal 1 0
      simpa only [Submodule.coe_inner, Fin.mk_one, Fin.zero_eta, Fin.reduceEq, ↓reduceIte] using this
    · change ⟪((bS 1 : S) : E), ((bS 1 : S) : E)⟫_ℝ = 1
      have := orthonormal_iff_ite.mp bS.orthonormal 1 1
      simpa only [Submodule.coe_inner, ↓reduceIte] using this
    · change ⟪((bS 1 : S) : E), u⟫_ℝ = 0
      exact (Submodule.mem_orthogonal S u).mp hu_mem _ (bS 1).property
    · change ⟪u, ((bS 0 : S) : E)⟫_ℝ = 0
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal S u).mp hu_mem _ (bS 0).property
    · change ⟪u, ((bS 1 : S) : E)⟫_ℝ = 0
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal S u).mp hu_mem _ (bS 1).property
    · change ⟪u, u⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  have hspan_top : Submodule.span ℝ (Set.range b) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hb_orth.linearIndependent, Fintype.card_fin, hdim])
  let e : OrthonormalBasis (Fin 3) ℝ E := OrthonormalBasis.mk hb_orth hspan_top.ge
  refine ⟨e, fun v hv ↦ ?_⟩
  have he2 : e 2 = u := by
    simp [e, OrthonormalBasis.coe_mk, b]
  rw [he2]
  have hvS : v ∈ S := by
    rw [← hv, ← hS_proj]
    exact Submodule.starProjection_apply_mem S v
  exact (Submodule.mem_orthogonal S u).mp hu_mem v hvS

omit [BorelSpace E] in
/-- **Transverse intersection lemma**: Two `HasUnitSmoothShrinkerGraphAt` surfaces
in `dim E = 3` passing through `q` with *distinct* tangent planes `Q₁ ≠ Q₂`
cannot be disjoint on any punctured ball `ball q r₀ \ {q}` (`r₀ > 0`). -/
public theorem not_disjoint_punctured_of_transverse_unitSmoothShrinkerGraphs
    (hdim : Module.finrank ℝ E = 3)
    {Z₁ Z₂ : Measure (SurfaceVarifoldPoint E)} {U₀₁ U₀₂ : Set E} {q : E} {r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (h₁ : HasUnitSmoothShrinkerGraphAt Z₁ U₀₁ q)
    (h₂ : HasUnitSmoothShrinkerGraphAt Z₂ U₀₂ q)
    {Q₁ Q₂ : SurfacePlane E}
    (hT₁ : HasStrongSurfaceTangent (surfaceVarifoldMass Z₁).support q Q₁)
    (hT₂ : HasStrongSurfaceTangent (surfaceVarifoldMass Z₂).support q Q₂)
    (hne : Q₁ ≠ Q₂) :
    ¬ Disjoint ((surfaceVarifoldMass Z₁).support ∩ (ball q r₀ \ {q}))
      ((surfaceVarifoldMass Z₂).support ∩ (ball q r₀ \ {q})) := by
  intro hdisj
  obtain ⟨e₁, he₁⟩ := exists_orthonormalBasis_of_surfacePlane hdim Q₁
  obtain ⟨e₂, he₂⟩ := exists_orthonormalBasis_of_surfacePlane hdim Q₂
  -- Normal vectors `e₁ 2` and `e₂ 2` are linearly independent because `Q₁ ≠ Q₂`.
  have hlin_ind : ¬ ∃ c : ℝ, e₂ 2 = c • e₁ 2 := by
    rintro ⟨c, hc⟩
    have hc_abs : |c| = 1 := by
      have h1 : ‖e₁ 2‖ = 1 := e₁.orthonormal.1 2
      have h2 : ‖e₂ 2‖ = 1 := e₂.orthonormal.1 2
      rw [hc, norm_smul, Real.norm_eq_abs, h1, mul_one] at h2
      exact h2
    obtain ⟨S₁, hS₁_dim, hS₁_proj⟩ := Q₁.property
    obtain ⟨S₂, hS₂_dim, hS₂_proj⟩ := Q₂.property
    have hS₁ : S₁ = (Submodule.span ℝ {e₁ 2})ᗮ := by
      have hsub : S₁ ≤ (Submodule.span ℝ {e₁ 2})ᗮ := by
        intro w hw
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        exact he₁ w (by
          rw [← hS₁_proj]
          exact Submodule.starProjection_eq_self_iff.mpr hw)
      refine Submodule.eq_of_le_of_finrank_eq hsub ?_
      have h2 : Module.finrank ℝ (Submodule.span ℝ {e₁ 2}) = 1 :=
        finrank_span_singleton (e₁.orthonormal.ne_zero 2)
      have h3 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {e₁ 2})
      omega
    have hS₂ : S₂ = (Submodule.span ℝ {e₂ 2})ᗮ := by
      have hsub : S₂ ≤ (Submodule.span ℝ {e₂ 2})ᗮ := by
        intro w hw
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        exact he₂ w (by
          rw [← hS₂_proj]
          exact Submodule.starProjection_eq_self_iff.mpr hw)
      refine Submodule.eq_of_le_of_finrank_eq hsub ?_
      have h2 : Module.finrank ℝ (Submodule.span ℝ {e₂ 2}) = 1 :=
        finrank_span_singleton (e₂.orthonormal.ne_zero 2)
      have h3 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {e₂ 2})
      omega
    have hspan_eq : Submodule.span ℝ {e₂ 2} = Submodule.span ℝ {e₁ 2} := by
      have hc0 : c ≠ 0 := by intro h; simp [h] at hc_abs
      rw [hc]
      exact Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc0) (e₁ 2)
    have hS_eq : S₁ = S₂ := by rw [hS₁, hS₂, hspan_eq]
    apply hne
    apply Subtype.ext
    rw [← hS₁_proj, ← hS₂_proj, hS_eq]
  -- Represent both surfaces as smooth classical shrinker graphs over `e₁` and `e₂`.
  obtain ⟨U₁, p₁, V₁, G₁, hg₁, hp₁, _, _, hG₁q, hG₁sm, hG₁res, hG₁tan, _⟩ := h₁.tangent_graph
  obtain ⟨U₂, p₂, V₂, G₂, hg₂, hp₂, _, _, hG₂q, hG₂sm, hG₂res, hG₂tan, _⟩ := h₂.tangent_graph
  have hQ₁_eq : Q₁ = chartSurfacePlane G₁ (p₁ q) (hg₁.regular.2.2 (p₁ q) hp₁).2.2.2 :=
    (hG₁tan Q₁).mp hT₁
  have hQ₂_eq : Q₂ = chartSurfacePlane G₂ (p₂ q) (hg₂.regular.2.2 (p₂ q) hp₂).2.2.2 :=
    (hG₂tan Q₂).mp hT₂
  have hG₁_tan_orth : ∀ v : Plane, ⟪fderiv ℝ G₁ (p₁ q) v, e₁ 2⟫_ℝ = 0 := by
    intro v
    apply he₁
    rw [hQ₁_eq]
    have hmem : fderiv ℝ G₁ (p₁ q) v ∈
        Submodule.span ℝ (range fun i : Fin 2 ↦ fderiv ℝ G₁ (p₁ q) (frame i)) := by
      have hdecomp : v = v.1 • frame 0 + v.2 • frame 1 := by ext <;> simp
      rw [hdecomp, map_add, map_smul, map_smul]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    exact Submodule.starProjection_eq_self_iff.mpr hmem
  have hG₂_tan_orth : ∀ v : Plane, ⟪fderiv ℝ G₂ (p₂ q) v, e₂ 2⟫_ℝ = 0 := by
    intro v
    apply he₂
    rw [hQ₂_eq]
    have hmem : fderiv ℝ G₂ (p₂ q) v ∈
        Submodule.span ℝ (range fun i : Fin 2 ↦ fderiv ℝ G₂ (p₂ q) (frame i)) := by
      have hdecomp : v = v.1 • frame 0 + v.2 • frame 1 := by ext <;> simp
      rw [hdecomp, map_add, map_smul, map_smul]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    exact Submodule.starProjection_eq_self_iff.mpr hmem
  obtain ⟨Ω₁, φ₁, u₁, hΩ₁o, hqΩ₁, _, hφ₁maps, _, hu₁sm, _, hu₁eq, hu₁q, hdu₁q, _⟩ :=
    exists_classicalShrinkerGraph_of_smooth_chart e₁ hg₁.2.1 hp₁ hG₁q hG₁sm
      (hg₁.regular.2.2 (p₁ q) hp₁).2.2.1 hG₁_tan_orth hG₁res
  obtain ⟨Ω₂, φ₂, u₂, hΩ₂o, hqΩ₂, _, hφ₂maps, _, hu₂sm, _, hu₂eq, hu₂q, hdu₂q, _⟩ :=
    exists_classicalShrinkerGraph_of_smooth_chart e₂ hg₂.2.1 hp₂ hG₂q hG₂sm
      (hg₂.regular.2.2 (p₂ q) hp₂).2.2.1 hG₂_tan_orth hG₂res
  -- Pick a nonzero vector `v` orthogonal to both `e₁ 2` and `e₂ 2`.
  let L₁₂ : E →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun x ↦ (⟪x, e₁ 2⟫_ℝ, ⟪x, e₂ 2⟫_ℝ)
      map_add' := fun x y ↦ by simp [inner_add_left]
      map_smul' := fun c x ↦ by simp [real_inner_smul_left] }
  have hker_ne : LinearMap.ker L₁₂ ≠ ⊥ := by
    intro hbot
    have hinj : Injective L₁₂ := LinearMap.ker_eq_bot.mp hbot
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [hdim, Module.finrank_prod, Module.finrank_self] at this
    omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hv₁ : ⟪v, e₁ 2⟫_ℝ = 0 := congrArg Prod.fst hv_ker
  have hv₂ : ⟪v, e₂ 2⟫_ℝ = 0 := congrArg Prod.snd hv_ker
  -- Define `Ψ : E → (ℝ × ℝ) × ℝ` with invertible derivative at `q`.
  let g₁ : E → ℝ := fun x ↦ ⟪x, e₁ 2⟫_ℝ - u₁ (frameCoord e₁ x)
  let g₂ : E → ℝ := fun x ↦ ⟪x, e₂ 2⟫_ℝ - u₂ (frameCoord e₂ x)
  let Ψ : E → (ℝ × ℝ) × ℝ := fun x ↦ ((g₁ x, g₂ x), ⟪x - q, v⟫_ℝ)
  have hΨ_q : Ψ q = ((0, 0), 0) := by
    simp [Ψ, g₁, g₂, hu₁q, hu₂q]
  have hW_open : IsOpen ((frameCoord e₁ ⁻¹' Ω₁) ∩ (frameCoord e₂ ⁻¹' Ω₂)) :=
    (hΩ₁o.preimage (frameCoord e₁).continuous).inter (hΩ₂o.preimage (frameCoord e₂).continuous)
  have hqW : q ∈ (frameCoord e₁ ⁻¹' Ω₁) ∩ (frameCoord e₂ ⁻¹' Ω₂) := ⟨hqΩ₁, hqΩ₂⟩
  have hΨ_smooth : ContDiffAt ℝ ∞ Ψ q := by
    have hg₁_sm : ContDiffAt ℝ ∞ g₁ q :=
      ((innerSL ℝ (e₁ 2)).contDiff.contDiffAt.congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by simp [real_inner_comm])).sub
        ((hu₁sm.contDiffAt (hΩ₁o.mem_nhds hqΩ₁)).comp q (frameCoord e₁).contDiff.contDiffAt)
    have hg₂_sm : ContDiffAt ℝ ∞ g₂ q :=
      ((innerSL ℝ (e₂ 2)).contDiff.contDiffAt.congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by simp [real_inner_comm])).sub
        ((hu₂sm.contDiffAt (hΩ₂o.mem_nhds hqΩ₂)).comp q (frameCoord e₂).contDiff.contDiffAt)
    have h3_sm : ContDiffAt ℝ ∞ (fun x : E ↦ ⟪x - q, v⟫_ℝ) q := by
      have : (fun x : E ↦ ⟪x - q, v⟫_ℝ) = fun x : E ↦ innerSL ℝ v (x - q) := by
        ext x; simp [real_inner_comm]
      rw [this]
      exact (innerSL ℝ v).contDiff.contDiffAt.comp q (contDiff_id.sub contDiff_const).contDiffAt
    exact (hg₁_sm.prodMk hg₂_sm).prodMk h3_sm
  let dΨ : E →L[ℝ] (ℝ × ℝ) × ℝ :=
    ((innerSL ℝ (e₁ 2)).prod (innerSL ℝ (e₂ 2))).prod (innerSL ℝ v)
  have hΨ_fderiv : HasFDerivAt Ψ dΨ q := by
    have hd1 : HasFDerivAt (fun x : E ↦ ⟪x, e₁ 2⟫_ℝ) (innerSL ℝ (e₁ 2)) q := by
      have : (fun x : E ↦ ⟪x, e₁ 2⟫_ℝ) = (innerSL ℝ (e₁ 2) : E → ℝ) := by
        ext x; simp [real_inner_comm]
      rw [this]
      exact (innerSL ℝ (e₁ 2)).hasFDerivAt (x := q)
    have hdu1 : HasFDerivAt (fun x : E ↦ u₁ (frameCoord e₁ x)) (0 : E →L[ℝ] ℝ) q := by
      have hu := ((hu₁sm.contDiffAt (hΩ₁o.mem_nhds hqΩ₁)).differentiableAt (by simp)).hasFDerivAt
      rw [hdu₁q] at hu
      have hc := hu.comp q (frameCoord e₁).hasFDerivAt
      rw [ContinuousLinearMap.zero_comp] at hc
      exact hc
    have hdg1 : HasFDerivAt g₁ (innerSL ℝ (e₁ 2)) q := by
      have hsub := hd1.sub hdu1
      rw [sub_zero] at hsub
      exact hsub
    have hd2 : HasFDerivAt (fun x : E ↦ ⟪x, e₂ 2⟫_ℝ) (innerSL ℝ (e₂ 2)) q := by
      have : (fun x : E ↦ ⟪x, e₂ 2⟫_ℝ) = (innerSL ℝ (e₂ 2) : E → ℝ) := by
        ext x; simp [real_inner_comm]
      rw [this]
      exact (innerSL ℝ (e₂ 2)).hasFDerivAt (x := q)
    have hdu2 : HasFDerivAt (fun x : E ↦ u₂ (frameCoord e₂ x)) (0 : E →L[ℝ] ℝ) q := by
      have hu := ((hu₂sm.contDiffAt (hΩ₂o.mem_nhds hqΩ₂)).differentiableAt (by simp)).hasFDerivAt
      rw [hdu₂q] at hu
      have hc := hu.comp q (frameCoord e₂).hasFDerivAt
      rw [ContinuousLinearMap.zero_comp] at hc
      exact hc
    have hdg2 : HasFDerivAt g₂ (innerSL ℝ (e₂ 2)) q := by
      have hsub := hd2.sub hdu2
      rw [sub_zero] at hsub
      exact hsub
    have hd3 : HasFDerivAt (fun x : E ↦ ⟪x - q, v⟫_ℝ) (innerSL ℝ v) q := by
      have : (fun x : E ↦ ⟪x - q, v⟫_ℝ) = fun x : E ↦ innerSL ℝ v (x - q) := by
        ext x; simp [real_inner_comm]
      rw [this]
      have hsub : HasFDerivAt (fun x : E ↦ x - q) (ContinuousLinearMap.id ℝ E) q :=
        (hasFDerivAt_id q).sub_const q
      have hc := (innerSL ℝ v).hasFDerivAt.comp q hsub
      rw [ContinuousLinearMap.comp_id] at hc
      exact hc
    exact (hdg1.prodMk hdg2).prodMk hd3
  have hdΨ_inj : Injective dΨ := by
    intro x y hxy
    have h0 : dΨ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    let w := x - y
    have hw1 : ⟪w, e₁ 2⟫_ℝ = 0 := by
      have := congrArg (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) h0
      simpa [dΨ, real_inner_comm] using this
    have hw2 : ⟪w, e₂ 2⟫_ℝ = 0 := by
      have := congrArg (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) h0
      simpa [dΨ, real_inner_comm] using this
    have hwv : ⟪w, v⟫_ℝ = 0 := by
      have := congrArg (fun p : (ℝ × ℝ) × ℝ ↦ p.2) h0
      simpa [dΨ, real_inner_comm] using this
    have hw_ker : w ∈ LinearMap.ker L₁₂ := by
      change (⟪w, e₁ 2⟫_ℝ, ⟪w, e₂ 2⟫_ℝ) = (0, 0)
      exact Prod.ext hw1 hw2
    have hker_dim : Module.finrank ℝ (LinearMap.ker L₁₂) = 1 := by
      have hsurj : Function.Surjective L₁₂ := by
        have hrk : Module.finrank ℝ (LinearMap.range L₁₂) = 2 := by
          by_contra hlt
          have hle : Module.finrank ℝ (LinearMap.range L₁₂) ≤ 2 := by
            simpa [Module.finrank_prod, Module.finrank_self] using
              Submodule.finrank_le (LinearMap.range L₁₂)
          have hne2 : Module.finrank ℝ (LinearMap.range L₁₂) ≤ 1 := by omega
          have he1_mem : (⟪e₁ 2, e₁ 2⟫_ℝ, ⟪e₁ 2, e₂ 2⟫_ℝ) ∈ LinearMap.range L₁₂ := ⟨e₁ 2, rfl⟩
          have he2_mem : (⟪e₂ 2, e₁ 2⟫_ℝ, ⟪e₂ 2, e₂ 2⟫_ℝ) ∈ LinearMap.range L₁₂ := ⟨e₂ 2, rfl⟩
          have h11 : ⟪e₁ 2, e₁ 2⟫_ℝ = 1 := by
            rw [real_inner_self_eq_norm_sq, e₁.orthonormal.1 2, one_pow]
          have h22 : ⟪e₂ 2, e₂ 2⟫_ℝ = 1 := by
            rw [real_inner_self_eq_norm_sq, e₂.orthonormal.1 2, one_pow]
          have hdet : 1 - ⟪e₁ 2, e₂ 2⟫_ℝ ^ 2 > 0 := by
            have hdiff_ne : e₂ 2 - ⟪e₁ 2, e₂ 2⟫_ℝ • e₁ 2 ≠ 0 := by
              intro hz
              exact hlin_ind ⟨⟪e₁ 2, e₂ 2⟫_ℝ, sub_eq_zero.mp hz⟩
            have hpos : 0 < ‖e₂ 2 - ⟪e₁ 2, e₂ 2⟫_ℝ • e₁ 2‖ ^ 2 :=
              sq_pos_of_pos (norm_pos_iff.mpr hdiff_ne)
            have hexp : ‖e₂ 2 - ⟪e₁ 2, e₂ 2⟫_ℝ • e₁ 2‖ ^ 2 = 1 - ⟪e₁ 2, e₂ 2⟫_ℝ ^ 2 := by
              rw [norm_sub_sq_real, e₂.orthonormal.1 2, real_inner_smul_right,
                norm_smul, Real.norm_eq_abs, e₁.orthonormal.1 2, mul_one, sq_abs,
                real_inner_comm (e₂ 2) (e₁ 2)]
              ring
            linarith
          have hspan1 : LinearMap.range L₁₂ =
              Submodule.span ℝ {(1, ⟪e₁ 2, e₂ 2⟫_ℝ)} := by
            refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
            · exact Submodule.span_le.mpr (singleton_subset_iff.mpr (by simpa [h11] using he1_mem))
            · have hne0 : ((1 : ℝ), ⟪e₁ 2, e₂ 2⟫_ℝ) ≠ 0 := by intro h; simp at h
              have hd1 : Module.finrank ℝ (Submodule.span ℝ {((1 : ℝ), ⟪e₁ 2, e₂ 2⟫_ℝ)}) = 1 :=
                finrank_span_singleton hne0
              have hd_ge : 1 ≤ Module.finrank ℝ (LinearMap.range L₁₂) := by
                rw [← hd1]
                exact Submodule.finrank_mono (Submodule.span_le.mpr
                  (singleton_subset_iff.mpr (by simpa [h11] using he1_mem)))
              omega
          rw [hspan1, Submodule.mem_span_singleton] at he2_mem
          obtain ⟨a, ha⟩ := he2_mem
          have ha1 : a = ⟪e₁ 2, e₂ 2⟫_ℝ := by
            have := congrArg Prod.fst ha
            simpa [real_inner_comm] using this
          have ha2 : a * ⟪e₁ 2, e₂ 2⟫_ℝ = 1 := by
            have := congrArg Prod.snd ha
            simpa [h22] using this
          rw [ha1] at ha2
          linarith
        exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
          (by simpa [Module.finrank_prod, Module.finrank_self] using hrk))
      have hrank := LinearMap.finrank_range_add_finrank_ker L₁₂
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrank
      simp only [hdim, Module.finrank_prod, Module.finrank_self] at hrank
      omega
    have hker_eq : LinearMap.ker L₁₂ = Submodule.span ℝ {v} :=
      (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (singleton_subset_iff.mpr hv_ker))
        (by rw [finrank_span_singleton hv_ne, hker_dim])).symm
    rw [hker_eq, Submodule.mem_span_singleton] at hw_ker
    obtain ⟨c, hc⟩ := hw_ker
    rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq] at hwv
    have hc0 : c = 0 := by
      have hvn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
      exact (mul_eq_zero.mp hwv).resolve_right hvn
    exact sub_eq_zero.mp (show w = 0 by rw [← hc, hc0, zero_smul])
  let L_equiv : E ≃L[ℝ] (ℝ × ℝ) × ℝ :=
    LinearEquiv.toContinuousLinearEquiv
      (LinearEquiv.ofBijective dΨ.toLinearMap
        ⟨hdΨ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by simp [hdim, Module.finrank_prod, Module.finrank_self])).mp hdΨ_inj⟩)
  have hStrict : HasStrictFDerivAt Ψ (L_equiv : E →L[ℝ] (ℝ × ℝ) × ℝ) q :=
    hΨ_smooth.hasStrictFDerivAt hΨ_fderiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  let H := hStrict.toOpenPartialHomeomorph Ψ
  have hq_src : q ∈ H.source := hStrict.mem_toOpenPartialHomeomorph_source
  have h0_tgt : ((0, 0), (0 : ℝ)) ∈ H.target := by
    have : Ψ q ∈ H.target := H.map_source hq_src
    simpa [hΨ_q] using this
  have hcont_symm : ContinuousAt H.symm ((0, 0), (0 : ℝ)) :=
    H.continuousAt_symm h0_tgt
  have hsymm_0 : H.symm ((0, 0), 0) = q := by
    have := H.left_inv hq_src
    have hcoe : H q = ((0, 0), 0) := by
      change Ψ q = ((0, 0), 0)
      exact hΨ_q
    rwa [hcoe] at this
  have hopen_good : IsOpen (ball q r₀ ∩ ((frameCoord e₁ ⁻¹' Ω₁) ∩ (frameCoord e₂ ⁻¹' Ω₂))) :=
    isOpen_ball.inter hW_open
  have hq_good : q ∈ ball q r₀ ∩ ((frameCoord e₁ ⁻¹' Ω₁) ∩ (frameCoord e₂ ⁻¹' Ω₂)) :=
    ⟨mem_ball_self hr₀, hqW⟩
  have hnhds : ∀ᶠ t : ℝ in 𝓝 0,
      ((0, 0), t) ∈ H.target ∧
      H.symm ((0, 0), t) ∈ ball q r₀ ∩ ((frameCoord e₁ ⁻¹' Ω₁) ∩ (frameCoord e₂ ⁻¹' Ω₂)) := by
    have hcurve : Tendsto (fun t : ℝ ↦ (((0 : ℝ), (0 : ℝ)), t)) (𝓝 0) (𝓝 (((0 : ℝ), (0 : ℝ)), (0 : ℝ))) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hcurve.eventually (H.open_target.mem_nhds h0_tgt),
      (hcont_symm.tendsto.comp hcurve).eventually
        (by rw [hsymm_0]; exact hopen_good.mem_nhds hq_good)] with t ht1 ht2
    exact ⟨ht1, ht2⟩
  obtain ⟨t, ⟨ht_tgt, ht_good⟩, ht_pos⟩ :=
    ((hnhds.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
  let x := H.symm ((0, 0), t)
  have hΨx : Ψ x = ((0, 0), t) := by
    have := H.right_inv ht_tgt
    exact this
  have hx_ne : x ≠ q := by
    intro hxq
    have ht0 : t = 0 := by
      have := congrArg (fun p : (ℝ × ℝ) × ℝ ↦ p.2) hΨx
      simpa [Ψ, hxq] using this.symm
    exact (mem_Ioi.mp ht_pos).ne' ht0
  have hx_g1 : g₁ x = 0 := by
    have := congrArg (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) hΨx
    simpa [Ψ] using this
  have hx_g2 : g₂ x = 0 := by
    have := congrArg (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) hΨx
    simpa [Ψ] using this
  have hx_mem1 : x ∈ (surfaceVarifoldMass Z₁).support := by
    have hfp : frameGraphParam e₁ u₁ (frameCoord e₁ x) = x := by
      have hrec := frameGraphParam_reconstruct e₁ x
      have hu : u₁ (frameCoord e₁ x) = ⟪x, e₁ 2⟫_ℝ := (sub_eq_zero.mp hx_g1).symm
      simp only [frameGraphParam, hu]
      exact hrec
    have him : x ∈ G₁ '' V₁ := by
      rw [← hfp, hu₁eq _ ht_good.2.1]
      exact ⟨_, hφ₁maps ht_good.2.1, rfl⟩
    exact (hg₁.2.2.1.subset him).1
  have hx_mem2 : x ∈ (surfaceVarifoldMass Z₂).support := by
    have hfp : frameGraphParam e₂ u₂ (frameCoord e₂ x) = x := by
      have hrec := frameGraphParam_reconstruct e₂ x
      have hu : u₂ (frameCoord e₂ x) = ⟪x, e₂ 2⟫_ℝ := (sub_eq_zero.mp hx_g2).symm
      simp only [frameGraphParam, hu]
      exact hrec
    have him : x ∈ G₂ '' V₂ := by
      rw [← hfp, hu₂eq _ ht_good.2.2]
      exact ⟨_, hφ₂maps ht_good.2.2, rfl⟩
    exact (hg₂.2.2.1.subset him).1
  exact Set.disjoint_left.mp hdisj ⟨hx_mem1, ht_good.1, hx_ne⟩ ⟨hx_mem2, ht_good.1, hx_ne⟩

omit [BorelSpace E] in
/-- **Uniqueness of smooth embedded shrinker ends through `q`**:
Two `HasUnitSmoothShrinkerGraphAt` surfaces in `dim E = 3` passing through `q`
cannot be disjoint on any punctured ball `ball q r₀ \ {q}` (`r₀ > 0`). -/
public theorem not_disjoint_punctured_of_unitSmoothShrinkerGraphs
    (hdim : Module.finrank ℝ E = 3)
    {Z₁ Z₂ : Measure (SurfaceVarifoldPoint E)} {U₀₁ U₀₂ : Set E} {q : E} {r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (h₁ : HasUnitSmoothShrinkerGraphAt Z₁ U₀₁ q)
    (h₂ : HasUnitSmoothShrinkerGraphAt Z₂ U₀₂ q) :
    ¬ Disjoint ((surfaceVarifoldMass Z₁).support ∩ (ball q r₀ \ {q}))
      ((surfaceVarifoldMass Z₂).support ∩ (ball q r₀ \ {q})) := by
  obtain ⟨_, p₁, _, G₁, hg₁, hp₁, _, _, hG₁q, _, _, hG₁tan, _⟩ := h₁.tangent_graph
  obtain ⟨_, p₂, _, G₂, hg₂, hp₂, _, _, hG₂q, _, _, hG₂tan, _⟩ := h₂.tangent_graph
  let Q₁ := chartSurfacePlane G₁ (p₁ q) (hg₁.regular.2.2 (p₁ q) hp₁).2.2.2
  let Q₂ := chartSurfacePlane G₂ (p₂ q) (hg₂.regular.2.2 (p₂ q) hp₂).2.2.2
  have hT₁ : HasStrongSurfaceTangent (surfaceVarifoldMass Z₁).support q Q₁ :=
    (hG₁tan Q₁).mpr rfl
  have hT₂ : HasStrongSurfaceTangent (surfaceVarifoldMass Z₂).support q Q₂ :=
    (hG₂tan Q₂).mpr rfl
  by_cases hQeq : Q₁ = Q₂
  · -- Same tangent plane: apply strong maximum principle on the preconnected punctured ball.
    intro hdisj
    obtain ⟨e, he⟩ := exists_orthonormalBasis_of_surfacePlane hdim Q₁
    have hG₁_tan_orth : ∀ v : Plane, ⟪fderiv ℝ G₁ (p₁ q) v, e 2⟫_ℝ = 0 := by
      intro v
      apply he
      have hmem : fderiv ℝ G₁ (p₁ q) v ∈
          Submodule.span ℝ (range fun i : Fin 2 ↦ fderiv ℝ G₁ (p₁ q) (frame i)) := by
        have hdecomp : v = v.1 • frame 0 + v.2 • frame 1 := by ext <;> simp
        rw [hdecomp, map_add, map_smul, map_smul]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      exact Submodule.starProjection_eq_self_iff.mpr hmem
    have hG₂_tan_orth : ∀ v : Plane, ⟪fderiv ℝ G₂ (p₂ q) v, e 2⟫_ℝ = 0 := by
      intro v
      apply he
      rw [hQeq]
      have hmem : fderiv ℝ G₂ (p₂ q) v ∈
          Submodule.span ℝ (range fun i : Fin 2 ↦ fderiv ℝ G₂ (p₂ q) (frame i)) := by
        have hdecomp : v = v.1 • frame 0 + v.2 • frame 1 := by ext <;> simp
        rw [hdecomp, map_add, map_smul, map_smul]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      exact Submodule.starProjection_eq_self_iff.mpr hmem
    obtain ⟨_, _, _, _, _, _, _, _, hG₁sm, hG₁res, _, _⟩ := h₁.tangent_graph
    obtain ⟨_, _, _, _, _, _, _, _, hG₂sm, hG₂res, _, _⟩ := h₂.tangent_graph
    obtain ⟨U₁', p₁', V₁', G₁', hg₁', hp₁', _, _, hG₁q', hG₁sm', hG₁res', hG₁tan', _⟩ :=
      h₁.tangent_graph
    obtain ⟨U₂', p₂', V₂', G₂', hg₂', hp₂', _, _, hG₂q', hG₂sm', hG₂res', hG₂tan', _⟩ :=
      h₂.tangent_graph
    have hQ₁_eq' : Q₁ = chartSurfacePlane G₁' (p₁' q) (hg₁'.regular.2.2 (p₁' q) hp₁').2.2.2 :=
      (hG₁tan' Q₁).mp hT₁
    have hQ₂_eq' : Q₂ = chartSurfacePlane G₂' (p₂' q) (hg₂'.regular.2.2 (p₂' q) hp₂').2.2.2 :=
      (hG₂tan' Q₂).mp hT₂
    have hG₁_orth' : ∀ v : Plane, ⟪fderiv ℝ G₁' (p₁' q) v, e 2⟫_ℝ = 0 := by
      intro v; apply he; rw [hQ₁_eq']
      have hmem : fderiv ℝ G₁' (p₁' q) v ∈
          Submodule.span ℝ (range fun i : Fin 2 ↦ fderiv ℝ G₁' (p₁' q) (frame i)) := by
        have hdecomp : v = v.1 • frame 0 + v.2 • frame 1 := by ext <;> simp
        rw [hdecomp, map_add, map_smul, map_smul]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      exact Submodule.starProjection_eq_self_iff.mpr hmem
    have hG₂_orth' : ∀ v : Plane, ⟪fderiv ℝ G₂' (p₂' q) v, e 2⟫_ℝ = 0 := by
      intro v; apply he; rw [hQeq, hQ₂_eq']
      have hmem : fderiv ℝ G₂' (p₂' q) v ∈
          Submodule.span ℝ (range fun i : Fin 2 ↦ fderiv ℝ G₂' (p₂' q) (frame i)) := by
        have hdecomp : v = v.1 • frame 0 + v.2 • frame 1 := by ext <;> simp
        rw [hdecomp, map_add, map_smul, map_smul]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      exact Submodule.starProjection_eq_self_iff.mpr hmem
    obtain ⟨Ω₁, φ₁, u₁, hΩ₁o, hqΩ₁, _, hφ₁maps, _, hu₁sm, _, hu₁eq, hu₁q, _, hu₁cl⟩ :=
      exists_classicalShrinkerGraph_of_smooth_chart e hg₁'.2.1 hp₁' hG₁q' hG₁sm'
        (hg₁'.regular.2.2 (p₁' q) hp₁').2.2.1 hG₁_orth' hG₁res'
    obtain ⟨Ω₂, φ₂, u₂, hΩ₂o, hqΩ₂, _, hφ₂maps, _, hu₂sm, _, hu₂eq, hu₂q, _, hu₂cl⟩ :=
      exists_classicalShrinkerGraph_of_smooth_chart e hg₂'.2.1 hp₂' hG₂q' hG₂sm'
        (hg₂'.regular.2.2 (p₂' q) hp₂').2.2.1 hG₂_orth' hG₂res'
    let y₀ := frameCoord e q
    have hp1 : frameGraphParam e u₁ y₀ = q := by
      have hrec := frameGraphParam_reconstruct e q
      simp only [frameGraphParam, y₀, hu₁q]
      exact hrec
    have hp2 : frameGraphParam e u₂ y₀ = q := by
      have hrec := frameGraphParam_reconstruct e q
      simp only [frameGraphParam, y₀, hu₂q]
      exact hrec
    have hcont₁ : ContinuousOn (frameGraphParam e u₁) Ω₁ :=
      (contDiffOn_frameGraphParam e hu₁sm).continuousOn
    have hcont₂ : ContinuousOn (frameGraphParam e u₂) Ω₂ :=
      (contDiffOn_frameGraphParam e hu₂sm).continuousOn
    have hnh1 : ∀ᶠ y in 𝓝 y₀, frameGraphParam e u₁ y ∈ ball q r₀ :=
      (hcont₁.continuousAt (hΩ₁o.mem_nhds hqΩ₁)).tendsto.eventually
        (by rw [hp1]; exact isOpen_ball.mem_nhds (mem_ball_self hr₀))
    have hnh2 : ∀ᶠ y in 𝓝 y₀, frameGraphParam e u₂ y ∈ ball q r₀ :=
      (hcont₂.continuousAt (hΩ₂o.mem_nhds hqΩ₂)).tendsto.eventually
        (by rw [hp2]; exact isOpen_ball.mem_nhds (mem_ball_self hr₀))
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ :=
      Metric.mem_nhds_iff.mp ((hnh1.and hnh2).and ((hΩ₁o.inter hΩ₂o).mem_nhds ⟨hqΩ₁, hqΩ₂⟩))
    let Ω := ball y₀ δ₁
    have hsub₁ : Ω ⊆ Ω₁ := fun y hy ↦ (hδ₁_sub hy).2.1
    have hsub₂ : Ω ⊆ Ω₂ := fun y hy ↦ (hδ₁_sub hy).2.2
    have hne_zero : ∀ y ∈ Ω \ {y₀}, u₁ y - u₂ y ≠ 0 := by
      intro y hy hz
      have hu_eq : u₁ y = u₂ y := sub_eq_zero.mp hz
      have hfg_eq : frameGraphParam e u₁ y = frameGraphParam e u₂ y := by
        simp [frameGraphParam, hu_eq]
      have hne_q : frameGraphParam e u₁ y ≠ q := by
        intro heq
        have hcy := congrArg (frameCoord e) heq
        have hcoord : frameCoord e (frameGraphParam e u₁ y) = y := by
          have h01 : ⟪e 0, e 1⟫_ℝ = 0 := e.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)
          have h10 : ⟪e 1, e 0⟫_ℝ = 0 := e.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0)
          have h02 : ⟪e 0, e 2⟫_ℝ = 0 := e.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2)
          have h12 : ⟪e 1, e 2⟫_ℝ = 0 := e.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)
          apply Prod.ext
          · change ⟪e 0, frameGraphParam e u₁ y⟫_ℝ = y.1
            simp [frameGraphParam, inner_add_right, real_inner_smul_right, h01, h02]
          · change ⟪e 1, frameGraphParam e u₁ y⟫_ℝ = y.2
            simp [frameGraphParam, inner_add_right, real_inner_smul_right, h10, h12]
        rw [hcoord] at hcy
        exact hy.2 hcy
      have hinfo := hδ₁_sub hy.1
      have hmem₁ : frameGraphParam e u₁ y ∈ (surfaceVarifoldMass Z₁).support := by
        have him : frameGraphParam e u₁ y ∈ G₁' '' V₁' := by
          rw [hu₁eq y hinfo.2.1]; exact ⟨_, hφ₁maps hinfo.2.1, rfl⟩
        exact (hg₁'.2.2.1.subset him).1
      have hmem₂ : frameGraphParam e u₂ y ∈ (surfaceVarifoldMass Z₂).support := by
        have him : frameGraphParam e u₂ y ∈ G₂' '' V₂' := by
          rw [hu₂eq y hinfo.2.2]; exact ⟨_, hφ₂maps hinfo.2.2, rfl⟩
        exact (hg₂'.2.2.1.subset him).1
      exact Set.disjoint_left.mp hdisj
        ⟨hmem₁, hinfo.1.1, hne_q⟩
        ⟨hfg_eq ▸ hmem₂, hfg_eq ▸ hinfo.1.1, hfg_eq ▸ hne_q⟩
    have hprec : IsPreconnected (Ω \ {y₀}) := isPreconnected_puncturedBall_plane hδ₁_pos
    have hcont_diff : ContinuousOn (fun y ↦ u₁ y - u₂ y) (Ω \ {y₀}) :=
      ((hu₁sm.continuousOn.mono hsub₁).sub (hu₂sm.continuousOn.mono hsub₂)).mono sdiff_subset
    have hno_cross : (∀ y ∈ Ω \ {y₀}, 0 < u₁ y - u₂ y) ∨ (∀ y ∈ Ω \ {y₀}, u₁ y - u₂ y < 0) := by
      by_contra h
      push Not at h
      obtain ⟨⟨y₁, hy₁, hle₁⟩, ⟨y₂, hy₂, hge₂⟩⟩ := h
      have hlt₁ : u₁ y₁ - u₂ y₁ < 0 := lt_of_le_of_ne hle₁ (hne_zero y₁ hy₁)
      have hgt₂ : 0 < u₁ y₂ - u₂ y₂ := lt_of_le_of_ne hge₂ (hne_zero y₂ hy₂).symm
      have hconn_im := hprec.image (fun y ↦ u₁ y - u₂ y) hcont_diff
      have h0_mem : (0 : ℝ) ∈ (fun y ↦ u₁ y - u₂ y) '' (Ω \ {y₀}) :=
        hconn_im.ordConnected.out ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩ ⟨hlt₁.le, hgt₂.le⟩
      obtain ⟨y₀', hy₀', hzero⟩ := h0_mem
      exact hne_zero y₀' hy₀' hzero
    have hC₁' : IsClassicalShrinkerGraphOn u₁ Ω :=
      ⟨hu₁cl.1.mono hsub₁, fun x hx ↦ hu₁cl.2 x (hsub₁ hx)⟩
    have hC₂' : IsClassicalShrinkerGraphOn u₂ Ω :=
      ⟨hu₂cl.1.mono hsub₂, fun x hx ↦ hu₂cl.2 x (hsub₂ hx)⟩
    have heq0 : u₁ y₀ = u₂ y₀ := hu₁q.trans hu₂q.symm
    have hEq : EqOn u₁ u₂ Ω := by
      rcases hno_cross with hpos | hneg
      · have hord : ∀ y ∈ Ω, u₂ y ≤ u₁ y := fun y hy ↦ by
          by_cases hy0 : y = y₀
          · rw [hy0, heq0]
          · linarith [hpos y ⟨hy, hy0⟩]
        exact eqOn_of_ordered_classicalShrinkerGraphs isOpen_ball
          (convex_ball y₀ δ₁).isPreconnected hC₁' hC₂' hord (mem_ball_self hδ₁_pos) heq0
      · have hord : ∀ y ∈ Ω, u₁ y ≤ u₂ y := fun y hy ↦ by
          by_cases hy0 : y = y₀
          · rw [hy0, heq0]
          · linarith [hneg y ⟨hy, hy0⟩]
        exact (eqOn_of_ordered_classicalShrinkerGraphs isOpen_ball
          (convex_ball y₀ δ₁).isPreconnected hC₂' hC₁' hord (mem_ball_self hδ₁_pos) heq0.symm).symm
    let z : Plane := (y₀.1 + δ₁ / 2, y₀.2)
    have hz_mem : z ∈ Ω := by
      simp only [Ω, z, Metric.mem_ball, dist_eq_norm]
      rw [show (y₀.1 + δ₁ / 2, y₀.2) - y₀ = (δ₁ / 2, 0) by ext <;> simp, Prod.norm_def]
      simp [abs_of_pos hδ₁_pos]
      linarith
    have hz_ne : z ≠ y₀ := by
      intro h; have := congrArg Prod.fst h; dsimp [z] at this; linarith
    exact hne_zero z ⟨hz_mem, hz_ne⟩ (sub_eq_zero.mpr (hEq hz_mem))
  · exact not_disjoint_punctured_of_transverse_unitSmoothShrinkerGraphs hdim hr₀ h₁ h₂ hT₁ hT₂ hQeq

end EndUniqueness

/-! ## Part 3: Weak shrinker restriction to a separated component -/

section SeparatedComponent

/-- If `W_h ⊆ U` is an open set separating a subset `A_h` of `(surfaceVarifoldMass W).support ∩ U`
from the rest of `(surfaceVarifoldMass W).support ∩ U`, and `m ≥ 1`, then
`V_h := (m : ℝ≥0∞)⁻¹ • W.restrict (Prod.fst ⁻¹' W_h)` satisfies
`IsWeakStaticSurfaceShrinkerOn V_h U`. -/
public theorem isWeakStaticSurfaceShrinkerOn_of_separated_component
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    (hW : IsWeakStaticSurfaceShrinker W)
    {U W_h : Set E} (_hU : IsOpen U) (hWh_open : IsOpen W_h) (_hWh_sub : W_h ⊆ U)
    (hClopen : ∀ x ∈ (surfaceVarifoldMass W).support ∩ U, x ∈ closure ((surfaceVarifoldMass W).support ∩ W_h) → x ∈ W_h)
    {m : ℕ} (hm : 0 < m) :
    let V_h := ((m : ℝ≥0∞)⁻¹) • W.restrict (Prod.fst ⁻¹' W_h)
    IsFiniteMeasureOnCompacts V_h ∧
    V_h ≤ W ∧
    IsWeakStaticSurfaceShrinkerOn V_h U := by
  intro V_h
  have hm_ne : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
  have hm_inv_le : (m : ℝ≥0∞)⁻¹ ≤ 1 := by
    have : (1 : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by exact_mod_cast hm
    exact ENNReal.inv_le_one.mpr this
  have hle : V_h ≤ W := by
    refine Measure.le_intro fun s hs _ ↦ ?_
    calc V_h s = ((m : ℝ≥0∞)⁻¹) * (W.restrict (Prod.fst ⁻¹' W_h)) s := by
          simp [V_h, smul_eq_mul]
      _ ≤ 1 * (W.restrict (Prod.fst ⁻¹' W_h)) s := by gcongr
      _ = (W.restrict (Prod.fst ⁻¹' W_h)) s := one_mul _
      _ ≤ W s := Measure.restrict_le_self s
  have hfin : IsFiniteMeasureOnCompacts V_h :=
    ⟨fun K hK ↦ (hle K).trans_lt (hK.measure_lt_top (μ := W))⟩
  refine ⟨hfin, hle, hfin, fun Y hY hK hYU ↦ ?_⟩
  -- Compact part of `tsupport Y` lying in `closure (spt W ∩ W_h)`.
  let K_h : Set E := tsupport Y ∩ closure ((surfaceVarifoldMass W).support ∩ W_h)
  have hKh_compact : IsCompact K_h := hK.inter_right isClosed_closure
  have hKh_sub : K_h ⊆ W_h := by
    intro x ⟨hxK, hxcl⟩
    have hxU : x ∈ U := hYU hxK
    have hxS : x ∈ (surfaceVarifoldMass W).support :=
      Measure.isClosed_support.closure_subset_iff.mpr (Set.inter_subset_left) hxcl
    exact hClopen x ⟨hxS, hxU⟩ hxcl
  -- Nested open sets `K_h ⊆ B₀ ⊆ closure B₀ ⊆ B ⊆ closure B ⊆ W_h`.
  obtain ⟨B, hB_open, hKh_B, hBcl_Wh, _⟩ :=
    exists_open_between_and_isCompact_closure hKh_compact hWh_open hKh_sub
  obtain ⟨B₀, hB₀_open, hKh_B₀, hB₀cl_B, _⟩ :=
    exists_open_between_and_isCompact_closure hKh_compact hB_open hKh_B
  -- Smooth cutoff `χ ≡ 1` on `closure B₀` with `support χ = closure B ⊆ W_h`.
  obtain ⟨χ, hχ_smooth, _, hχ_supp, hχ_one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) hB_open isClosed_closure hB₀cl_B
  have hχ_tsupp : tsupport χ ⊆ W_h := by
    rwa [tsupport, hχ_supp]
  let Z : E → E := fun x ↦ χ x • Y x
  have hZ_smooth : ContDiff ℝ 1 Z := hχ_smooth.smul hY
  have hZ_compact : HasCompactSupport Z :=
    hK.mono fun x hx ↦ by
      rw [Function.mem_support] at hx ⊢
      intro hYx
      exact hx (by simp [Z, hYx])
  have hZ_tsupp : tsupport Z ⊆ W_h :=
    (closure_mono (fun x hx ↦ by
      have hχx : x ∈ Function.support χ := fun h0 ↦ hx (by simp [Z, h0])
      exact hχx)).trans hχ_tsupp
  -- Helper: if `f` vanishes outside `tsupport`, then divergence and drift vanish too.
  have hdiv_zero : ∀ (f : E → E) (p : SurfaceVarifoldPoint E),
      p.1 ∉ tsupport f → surfaceVarifoldDivergence f p = 0 := by
    intro f p hp
    have hev : f =ᶠ[𝓝 p.1] 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hp] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    simp [surfaceVarifoldDivergence, hev.fderiv_eq]
  have hdrift_zero : ∀ (f : E → E) (p : SurfaceVarifoldPoint E),
      p.1 ∉ tsupport f → surfaceVarifoldDriftTest f p = 0 := by
    intro f p hp
    simp [surfaceVarifoldDriftTest, image_eq_zero_of_notMem_tsupport hp]
  -- Pointwise agreement of `Z` and `Y` on `W_h ∩ (spt W ∩ W_h)`.
  have hZ_eq_Y_div : ∀ p : SurfaceVarifoldPoint E,
      p.1 ∈ W_h → p.1 ∈ (surfaceVarifoldMass W).support →
      surfaceVarifoldDivergence Z p = surfaceVarifoldDivergence Y p := by
    intro p hpWh hpS
    by_cases hmem : p.1 ∈ tsupport Y
    · have hpB₀ : p.1 ∈ B₀ := hKh_B₀ ⟨hmem, subset_closure ⟨hpS, hpWh⟩⟩
      have hev : Z =ᶠ[𝓝 p.1] Y := by
        filter_upwards [hB₀_open.mem_nhds hpB₀] with z hz
        simp [Z, (hχ_one z).mp (subset_closure hz)]
      simp [surfaceVarifoldDivergence, hev.fderiv_eq]
    · have hnotZ : p.1 ∉ tsupport Z := fun hz ↦ hmem (by
        have hsub : Function.support Z ⊆ Function.support Y := fun x hx hYx ↦
          hx (by simp [Z, hYx])
        exact closure_mono hsub hz)
      rw [hdiv_zero Z p hnotZ, hdiv_zero Y p hmem]
  have hZ_eq_Y_drift : ∀ p : SurfaceVarifoldPoint E,
      p.1 ∈ W_h → p.1 ∈ (surfaceVarifoldMass W).support →
      surfaceVarifoldDriftTest Z p = surfaceVarifoldDriftTest Y p := by
    intro p hpWh hpS
    by_cases hmem : p.1 ∈ tsupport Y
    · have hpB₀ : p.1 ∈ B₀ := hKh_B₀ ⟨hmem, subset_closure ⟨hpS, hpWh⟩⟩
      simp [surfaceVarifoldDriftTest, Z, (hχ_one p.1).mp (subset_closure hpB₀)]
    · have hnotZ : p.1 ∉ tsupport Z := fun hz ↦ hmem (by
        have hsub : Function.support Z ⊆ Function.support Y := fun x hx hYx ↦
          hx (by simp [Z, hYx])
        exact closure_mono hsub hz)
      rw [hdrift_zero Z p hnotZ, hdrift_zero Y p hmem]
  -- Support of `W` is full measure for `W`.
  have hae_supp : ∀ᵐ p ∂W, p.1 ∈ (surfaceVarifoldMass W).support := by
    have hnull : surfaceVarifoldMass W ((surfaceVarifoldMass W).support)ᶜ = 0 :=
      Measure.measure_compl_support
    have hpre : W (Prod.fst ⁻¹' ((surfaceVarifoldMass W).support)ᶜ) = 0 := by
      simpa [surfaceVarifoldMass, Measure.map_apply measurable_fst
        (Measure.isClosed_support.isOpen_compl.measurableSet)] using hnull
    rw [ae_iff]
    exact hpre
  have hWh_meas : MeasurableSet (Prod.fst ⁻¹' W_h : Set (SurfaceVarifoldPoint E)) :=
    hWh_open.measurableSet.preimage measurable_fst
  -- Compute integrals of `Z` against `W` as `m` times integrals of `Y` against `V_h`.
  have hdiv_scale : surfaceVarifoldFirstVariation W Z = (m : ℝ) * surfaceVarifoldFirstVariation V_h Y := by
    have h1 : ∫ p, surfaceVarifoldDivergence Z p ∂W =
        ∫ p in Prod.fst ⁻¹' W_h, surfaceVarifoldDivergence Z p ∂W := by
      rw [← integral_indicator hWh_meas]
      congr 1; ext p
      by_cases hp : p.1 ∈ W_h
      · simp [Set.indicator_of_mem, hp]
      · simp [Set.indicator_of_notMem, hp, hdiv_zero Z p (fun hz ↦ hp (hZ_tsupp hz))]
    have h2 : ∫ p, surfaceVarifoldDivergence Z p ∂(W.restrict (Prod.fst ⁻¹' W_h)) =
        ∫ p, surfaceVarifoldDivergence Y p ∂(W.restrict (Prod.fst ⁻¹' W_h)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hWh_meas, ae_restrict_of_ae hae_supp] with p hpWh hpS
      exact hZ_eq_Y_div p hpWh hpS
    have h3 : ∫ p, surfaceVarifoldDivergence Y p ∂V_h =
        (m : ℝ)⁻¹ * ∫ p, surfaceVarifoldDivergence Y p ∂(W.restrict (Prod.fst ⁻¹' W_h)) := by
      simp [V_h, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    simp only [surfaceVarifoldFirstVariation]
    rw [h1, h2, h3]
    have hm_r : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp [hm_r]
  have hdrift_scale : ∫ p, surfaceVarifoldDriftTest Z p ∂W =
      (m : ℝ) * ∫ p, surfaceVarifoldDriftTest Y p ∂V_h := by
    have h1 : ∫ p, surfaceVarifoldDriftTest Z p ∂W =
        ∫ p in Prod.fst ⁻¹' W_h, surfaceVarifoldDriftTest Z p ∂W := by
      rw [← integral_indicator hWh_meas]
      congr 1; ext p
      by_cases hp : p.1 ∈ W_h
      · simp [Set.indicator_of_mem, hp]
      · simp [Set.indicator_of_notMem, hp, hdrift_zero Z p (fun hz ↦ hp (hZ_tsupp hz))]
    have h2 : ∫ p, surfaceVarifoldDriftTest Z p ∂(W.restrict (Prod.fst ⁻¹' W_h)) =
        ∫ p, surfaceVarifoldDriftTest Y p ∂(W.restrict (Prod.fst ⁻¹' W_h)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hWh_meas, ae_restrict_of_ae hae_supp] with p hpWh hpS
      exact hZ_eq_Y_drift p hpWh hpS
    have h3 : ∫ p, surfaceVarifoldDriftTest Y p ∂V_h =
        (m : ℝ)⁻¹ * ∫ p, surfaceVarifoldDriftTest Y p ∂(W.restrict (Prod.fst ⁻¹' W_h)) := by
      simp [V_h, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    rw [h1, h2, h3]
    have hm_r : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp [hm_r]
  have hEqW := hW Z hZ_smooth hZ_compact
  rw [hdiv_scale, hdrift_scale] at hEqW
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have : (m : ℝ) * surfaceVarifoldFirstVariation V_h Y =
      (m : ℝ) * ((1 / 2 : ℝ) * ∫ p, surfaceVarifoldDriftTest Y p ∂V_h) := by linarith
  exact mul_left_cancel₀ hm_pos.ne' this

end SeparatedComponent

end LeanGeometry.Ilmanen1995
