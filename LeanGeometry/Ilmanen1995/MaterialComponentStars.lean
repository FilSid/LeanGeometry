module

public import LeanGeometry.Ilmanen1995.EmbeddedStarDisks
public import LeanGeometry.Ilmanen1995.MaterialComponents
import Mathlib.Tactic.Linarith

/-! # Projection stars on whole components of the material ball

Ilmanen (1995), pp. 23–24, (24). Fix the patch assigned to each possible
anchor in a compact window before choosing the material comparison or the
regular radius. If the number of components equals the multiplicity, these
patches cut out the entire components in the material domain, up to the
permutation given by the anchors. No injectivity of the material immersion
is needed.
-/

namespace LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas.ProjectionStarCover

open Function Metric Set TopologicalSpace Topology ProperImmersedSurfaceSlice
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {K : Set A.manifold} (C : A.ProjectionStarCover K)

/-- One index at every possible anchor, with a common extrinsic radius. -/
public structure ComponentStars where
  radius : ℝ
  pos : 0 < radius
  index : K → K
  selected : ∀ q, index q ∈ C.centers
  mem : ∀ q, q.val ∈ C.patch (index q)
  sub : ∀ q, ∀ W : Set A.manifold, IsPreconnected W → q.val ∈ W →
    W ⊆ A.immersion ⁻¹' ball (A.immersion q.val) (2 * radius) → W ⊆ C.patch (index q)

public theorem nonempty_componentStars (hK : IsCompact K) : Nonempty C.ComponentStars := by
  obtain ⟨δ, hδ, h⟩ := C.exists_connected_patch_radius hK
  choose i hi hsub using fun q : K ↦ h q.val q.property
  refine ⟨δ / 2, half_pos hδ, i, hi, ?_, ?_⟩
  · intro q
    exact hsub q _ isPreconnected_singleton (mem_singleton q.val)
      (singleton_subset_iff.mpr (mem_ball_self hδ)) (subset_closure (mem_singleton q.val))
  intro q W hW hq hd
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hd
  exact subset_closure.trans (hsub q W hW hq hd)

namespace ComponentStars

variable {C} (s : C.ComponentStars)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    {V : Opens A.manifold} {U : Opens M} {X : M → E} {p : E} {r : ℝ}

/-- Center for one point of a fiber over the core. -/
@[expose] public noncomputable def center (hK : A.immersion ⁻¹' {p} ⊆ K)
    (q : ↥(A.immersion ⁻¹' {p})) : K :=
  s.index ⟨q.val, hK q.property⟩

public theorem formula_center (hK : A.immersion ⁻¹' {p} ⊆ K)
    (q : ↥(A.immersion ⁻¹' {p})) :
    C.formula (s.center hK q) p = q.val := by
  have hq : A.immersion q.val = p := q.property
  have hm := s.mem ⟨q.val, hK q.property⟩
  exact (congrArg (C.formula (s.center hK q)) hq.symm).trans
    (C.formula_immersion (C.closure_patch_subset _ (subset_closure hm)))

/-- Different anchors above one ambient point have disjoint patches,
since an intersection would put both anchors in the same embedded window. -/
public theorem disjoint (hK : A.immersion ⁻¹' {p} ⊆ K)
    {q q' : ↥(A.immersion ⁻¹' {p})} (hne : q ≠ q') :
    Disjoint (C.patch (s.center hK q)) (C.patch (s.center hK q')) := by
  apply disjoint_left.mpr
  intro x hx hx'
  have hw := C.star (s.center hK q) (s.center hK q')
    ⟨x, subset_closure hx, subset_closure hx'⟩ (subset_closure (s.mem ⟨q'.val, hK q'.property⟩))
  have he := C.formula_immersion hw
  rw [show A.immersion q'.val = p from q'.property, s.formula_center] at he
  exact hne (Subtype.ext he)

/-- The map sending an anchor to the component containing its material
representative is a bijection. Intersecting the corresponding open patch
with the full closed material cut recovers exactly that component. -/
public theorem exists_component_equiv (hK : A.immersion ⁻¹' {p} ⊆ K)
    (g : Diffeomorph IP IP V U ∞) (hV : A.immersion ⁻¹' {p} ⊆ V)
    (hU : X ⁻¹' closedBall p r ⊆ U)
    (hclose : ∀ y : V, dist (X (g y).val) (A.immersion y.val) < r) (hr : r ≤ s.radius)
    [Finite ↥(A.immersion ⁻¹' {p})] [Finite (ConnectedComponents ↥(X ⁻¹' closedBall p r))]
    (hc : Nat.card (ConnectedComponents ↥(X ⁻¹' closedBall p r)) =
      Nat.card ↥(A.immersion ⁻¹' {p})) :
    ∃ e : ↥(A.immersion ⁻¹' {p}) ≃ ConnectedComponents ↥(X ⁻¹' closedBall p r),
      ∀ q, (g ⟨q.val, hV q.property⟩).val ∈ materialComponent (e q) ∧
        materialComponent (e q) = C.materialPatch g (s.center hK q) ∩ X ⁻¹' closedBall p r := by
  classical
  let B := X ⁻¹' closedBall p r
  let a (q : ↥(A.immersion ⁻¹' {p})) : V := ⟨q.val, hV q.property⟩
  let b (q : ↥(A.immersion ⁻¹' {p})) : B := ⟨(g (a q)).val, by
    have hd := hclose (a q)
    rw [show A.immersion (a q).val = p from q.property] at hd
    exact mem_closedBall.mpr hd.le⟩
  let f (q) := ConnectedComponents.mk (b q)
  let lab (x : B) := (g.symm ⟨x.val, hU x.property⟩).val
  have hl : Continuous lab :=
    continuous_subtype_val.comp (g.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hd (x : B) : dist (A.immersion (lab x)) p < 2 * s.radius := by
    let y := g.symm ⟨x.val, hU x.property⟩
    have h := hclose y
    rw [show (g y).val = x.val from congrArg Subtype.val (g.apply_symm_apply _),
      dist_comm] at h
    have hx : dist (X x.val) p ≤ r := mem_closedBall.mp x.property
    change dist (A.immersion y.val) p < _
    linarith only [dist_triangle (A.immersion y.val) (X x.val) p, h, hx, hr]
  have hsub (q) : materialComponent (f q) ⊆ C.materialPatch g (s.center hK q) := by
    let W := lab '' connectedComponent (b q)
    have hW : IsPreconnected W := isPreconnected_connectedComponent.image _ hl.continuousOn
    have hw : q.val ∈ W := ⟨b q, mem_connectedComponent,
      congrArg Subtype.val (g.symm_apply_apply (a q))⟩
    have hnear : W ⊆ A.immersion ⁻¹' ball (A.immersion q.val) (2 * s.radius) := by
      rw [show A.immersion q.val = p from q.property]
      rintro _ ⟨x, _, rfl⟩
      exact mem_ball.mpr (hd x)
    have hi := s.sub ⟨q.val, hK q.property⟩ W hW hw hnear
    unfold materialComponent f
    rw [connectedComponents_preimage_singleton]
    rintro _ ⟨x, hx, rfl⟩
    exact (C.mem_materialPatch g (hU x.property)).mpr (hi (mem_image_of_mem _ hx))
  have hb (q) : (b q).val ∈ materialComponent (f q) := ⟨b q, rfl, rfl⟩
  have hsep (q q') (x : B) (hx : x.val ∈ C.materialPatch g (s.center hK q))
      (hx' : x.val ∈ materialComponent (f q')) : q = q' := by
    by_contra hn
    exact disjoint_left.mp (s.disjoint hK hn)
      ((C.mem_materialPatch g (hU x.property)).mp hx)
      ((C.mem_materialPatch g (hU x.property)).mp (hsub q' hx'))
  let := Fintype.ofFinite ↥(A.immersion ⁻¹' {p})
  let := Fintype.ofFinite (ConnectedComponents B)
  have hf : Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩
    · intro q q' he
      exact hsep q q' (b q) (hsub q (hb q)) (he ▸ hb q)
    simpa only [Nat.card_eq_fintype_card] using hc.symm
  refine ⟨Equiv.ofBijective f hf, fun q ↦ ⟨hb q, Subset.antisymm (subset_inter (hsub q) ?_) ?_⟩⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  rintro x ⟨hx, hxB⟩
  let z : B := ⟨x, hxB⟩
  obtain ⟨q', hq'⟩ := hf.surjective (ConnectedComponents.mk z)
  have hz : z.val ∈ materialComponent (f q') := ⟨z, hq'.symm, rfl⟩
  exact (hsep q q' z hx hz).symm ▸ hz

end ComponentStars

end LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas.ProjectionStarCover
