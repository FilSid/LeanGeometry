module

public import LeanGeometry.Ilmanen1995.PlanarCrosscutIteration
import all LeanGeometry.Ilmanen1995.ComplementCrosscut
import LeanGeometry.Ilmanen1995.PlanarCrosscutConnectivity
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FinCases

/-! # Boundary transversality of actual distance-minimizing crosscuts -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Metric Set
open scoped InnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A minimum-distance point on a differentiably parametrized
two-sided boundary arc has the displacement to the other endpoint
orthogonal to the actual boundary velocity. -/
public theorem inner_eq_zero_of_dist_minimizing_curve
    {A : Set V} {p q v : V} {γ : ℝ → V} {s : ℝ}
    (hγ : HasDerivAt γ v s) (hγs : γ s = p)
    (hNear : ∀ᶠ t : ℝ in 𝓝 s, γ t ∈ A)
    (hmin : ∀ x ∈ A, dist p q ≤ dist x q) :
    ⟪q-p,v⟫_ℝ = 0 := by
  have hF := (hγ.sub_const q).norm_sq
  have hM : IsLocalMin (fun t : ℝ ↦ ‖γ t-q‖ ^ 2) s := by
    change ∀ᶠ t : ℝ in 𝓝 s, ‖γ s-q‖ ^ 2 ≤ ‖γ t-q‖ ^ 2
    rw [hγs]
    filter_upwards [hNear] with t ht
    have hN := hmin (γ t) ht
    rw [dist_eq_norm,dist_eq_norm] at hN
    exact pow_le_pow_left₀ (norm_nonneg _) hN _
  have hZ := hM.hasDerivAt_eq_zero hF
  change 2 * ⟪γ s-q,v⟫_ℝ = 0 at hZ
  rw [hγs] at hZ
  have hpq : ⟪p-q,v⟫_ℝ = 0 := by linarith
  rw [← neg_sub p q,inner_neg_left,hpq,neg_zero]

/-- If the original boundary piece has only a right-hand arc at the
minimizing endpoint, differentiation gives the one-sided angular
sign towards the emitted crosscut. -/
public theorem inner_nonpos_of_dist_minimizing_right_curve
    {A : Set V} {p q v : V} {γ : ℝ → V} {s : ℝ}
    (hγ : HasDerivWithinAt γ v (Ici s) s) (hγs : γ s = p)
    (hNear : ∀ᶠ t : ℝ in 𝓝[≥] s, γ t ∈ A)
    (hmin : ∀ x ∈ A, dist p q ≤ dist x q) :
    ⟪q-p,v⟫_ℝ ≤ 0 := by
  have hF := (hγ.sub_const q).norm_sq
  have hM : IsLocalMinOn (fun t : ℝ ↦ ‖γ t-q‖ ^ 2) (Ici s) s := by
    change ∀ᶠ t : ℝ in 𝓝[≥] s, ‖γ s-q‖ ^ 2 ≤ ‖γ t-q‖ ^ 2
    rw [hγs]
    filter_upwards [hNear] with t ht
    have hN := hmin (γ t) ht
    rw [dist_eq_norm,dist_eq_norm] at hN
    exact pow_le_pow_left₀ (norm_nonneg _) hN _
  have hC : (1 : ℝ) ∈ posTangentConeAt (Ici s) s := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [segment_eq_Icc (by linarith : s ≤ s+1)]
    exact Icc_subset_Ici_self
  have hZ := hM.hasFDerivWithinAt_nonneg hF.hasFDerivWithinAt hC
  change 0 ≤ (1 : ℝ) • (2 * ⟪γ s-q,v⟫_ℝ) at hZ
  rw [one_smul,hγs] at hZ
  rw [← neg_sub p q,inner_neg_left]
  linarith

omit [InnerProductSpace ℝ V] in
/-- A boundary curve lying locally in the full closed complement
lies in the endpoint's selected part if the other part is closed
and disjoint. This permits the minimizing comparison on that arc. -/
public theorem eventually_mem_complement_part_of_continuous_curve
    {A B : Set V} (hB : IsClosed B) (hAB : Disjoint A B)
    {p : V} (hp : p ∈ A) {γ : ℝ → V} {s : ℝ}
    (hγ : ContinuousAt γ s) (hγs : γ s = p)
    (hNear : ∀ᶠ t in 𝓝 s, γ t ∈ A ∪ B) :
    ∀ᶠ t in 𝓝 s, γ t ∈ A := by
  have hAway : γ s ∈ Bᶜ := by
    rw [hγs]
    exact fun h ↦ disjoint_left.mp hAB hp h
  filter_upwards [hNear,hγ.eventually (hB.isOpen_compl.mem_nhds hAway)] with t ht htB
  exact ht.resolve_right htB

/-- A differentiable function positive on the interior of an
outgoing material segment has nonnegative first derivative along
the segment at an endpoint where the function vanishes. The
hypothesis is local at the endpoint. -/
public theorem crosscut_direction_nonneg_of_positive_side
    {U : Set V} {p q : V} (hInside : openSegment ℝ p q ⊆ U)
    {g : V → ℝ} {L : V →L[ℝ] ℝ} (hg : HasFDerivAt g L p)
    (hg₀ : g p = 0) (hPos : ∀ᶠ x in 𝓝 p, x ∈ U → 0 < g x) :
    0 ≤ L (q-p) := by
  let S := insert p (openSegment ℝ p q)
  have hM : IsLocalMinOn g S p := by
    change ∀ᶠ z in 𝓝[S] p, g p ≤ g z
    filter_upwards [self_mem_nhdsWithin,(hPos.mono fun _ hx ↦ hx).filter_mono nhdsWithin_le_nhds]
      with z hz hZ
    rcases mem_insert_iff.mp hz with rfl | hz
    · exact le_rfl
    · rw [hg₀]
      exact (hZ (hInside hz)).le
  exact hM.hasFDerivWithinAt_nonneg hg.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_openSegment_subset (subset_insert p _))

private theorem nonzero_directional_derivative_of_planar_normal
    [FiniteDimensional ℝ V] (hDim : Module.finrank ℝ V = 2)
    {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) (hOrth : ⟪u,v⟫_ℝ = 0)
    {L : V →L[ℝ] ℝ} (hL : L ≠ 0) (hT : L v = 0) :
    L u ≠ 0 := by
  intro hLu
  have hInd : LinearIndependent ℝ ![v,u] := by
    apply (LinearIndependent.pair_iff' hv).mpr
    intro a ha
    have hO := congrArg (fun w ↦ ⟪w,v⟫_ℝ) ha
    rw [real_inner_smul_left,hOrth] at hO
    have hSelf : ⟪v,v⟫_ℝ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
    have hA := (mul_eq_zero.mp hO).resolve_right hSelf
    exact hu (by simpa only [hA,zero_smul] using ha.symm)
  have hSpan := hInd.span_eq_top_of_card_eq_finrank (by simp [hDim])
  have hKer : Submodule.span ℝ (range (![v,u] : Fin 2 → V)) ≤ L.toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hT
    · exact hLu
  apply hL
  apply ContinuousLinearMap.ext
  intro w
  have hw : w ∈ Submodule.span ℝ (range (![v,u] : Fin 2 → V)) :=
    hSpan.symm ▸ Submodule.mem_top
  exact LinearMap.mem_ker.mp (hKer hw)

/-- At a smooth planar endpoint, a distance-minimizing proper
crosscut is normal to the actual regular boundary arc and strictly
enters the positive side of its differentiable defining function.
At an arc endpoint only the one-sided sign theorem applies. -/
public theorem minimizing_crosscut_transverse_of_smooth_boundary
    [FiniteDimensional ℝ V] (hDim : Module.finrank ℝ V = 2)
    {U A : Set V} {p q v : V} (hpq : p ≠ q) (hInside : openSegment ℝ p q ⊆ U)
    (hmin : ∀ x ∈ A, dist p q ≤ dist x q)
    {γ : ℝ → V} {s : ℝ} (hγ : HasDerivAt γ v s) (hγs : γ s = p) (hv : v ≠ 0)
    (hNear : ∀ᶠ t in 𝓝 s, γ t ∈ A)
    {g : V → ℝ} {L : V →L[ℝ] ℝ} (hg : HasFDerivAt g L p) (hg₀ : g p = 0) (hL : L ≠ 0)
    (hLevel : ∀ᶠ t in 𝓝 s, g (γ t) = 0)
    (hPos : ∀ᶠ x in 𝓝 p, x ∈ U → 0 < g x) :
    ⟪q-p,v⟫_ℝ = 0 ∧ L v = 0 ∧ 0 < L (q-p) := by
  have hOrth := inner_eq_zero_of_dist_minimizing_curve hγ hγs hNear hmin
  have hgAt : HasFDerivAt g L (γ s) := hγs.symm ▸ hg
  have hD := hgAt.comp_hasDerivAt s hγ
  have hEq : g ∘ γ =ᶠ[𝓝 s] (fun _ ↦ (0 : ℝ)) := hLevel
  have hT := hD.deriv.symm.trans hEq.deriv_eq
  have hTan : L v = 0 := by simpa using hT
  exact ⟨hOrth,hTan,lt_of_le_of_ne
    (crosscut_direction_nonneg_of_positive_side hInside hg hg₀ hPos)
    (nonzero_directional_derivative_of_planar_normal hDim
      (sub_ne_zero.mpr hpq.symm) hv hOrth hL hTan).symm⟩

section Geometry

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The same chosen pair that minimizes distance between two
complementary parts gives a genuine proper segment. This fixed-pair
version retains the minimizing information needed at its endpoints. -/
public theorem minimizing_segment_crosscut_geometry
    {A B : Set W} {p q : W} (hp : p ∈ A) (hq : q ∈ B) (hpq : p ≠ q)
    (hmin : ∀ x ∈ A, ∀ y ∈ B, dist p q ≤ dist x y) :
    let U := (A ∪ B)ᶜ
    p ∈ frontier U ∧ q ∈ frontier U ∧
      openSegment ℝ p q ⊆ U ∧ segment ℝ p q ∩ Uᶜ = {p,q} ∧
      Topology.IsClosedEmbedding (fun t : Icc (0 : ℝ) 1 ↦ AffineMap.lineMap p q t.val) ∧
      IsProperMap (fun t : Icc (0 : ℝ) 1 ↦ AffineMap.lineMap p q t.val) := by
  intro U
  have hd : 0 < dist p q := dist_pos.mpr hpq
  have hIn : openSegment ℝ p q ⊆ U := by
    rw [openSegment_eq_image_lineMap]
    rintro _ ⟨t,ht,rfl⟩ (hA | hB)
    · have h := hmin _ hA _ hq
      rw [dist_lineMap_right,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ht.2)] at h
      nlinarith [mul_pos ht.1 hd]
    · have h := hmin _ hp _ hB
      rw [dist_left_lineMap,Real.norm_eq_abs,abs_of_pos ht.1] at h
      nlinarith [mul_pos (sub_pos.mpr ht.2) hd]
  have hCl : segment ℝ p q ⊆ closure U := by
    rw [← closure_openSegment]
    exact closure_mono hIn
  have hP : p ∈ Uᶜ := fun h ↦ h (Or.inl hp)
  have hQ : q ∈ Uᶜ := fun h ↦ h (Or.inr hq)
  have hFront (z : W) (hz : z ∈ segment ℝ p q) (ho : z ∈ Uᶜ) : z ∈ frontier U :=
    ⟨hCl hz,fun hi ↦ ho (interior_subset hi)⟩
  have hEnds : segment ℝ p q ∩ Uᶜ = {p,q} := by
    apply le_antisymm
    · rintro z ⟨hz,hn⟩
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨t,ht,rfl⟩ := hz
      by_cases h₀ : t = 0
      · rw [h₀,lineMap_apply_zero]
        exact mem_insert _ _
      by_cases h₁ : t = 1
      · rw [h₁,lineMap_apply_one]
        exact mem_insert_of_mem _ (mem_singleton _)
      have hI : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm h₀),lt_of_le_of_ne ht.2 h₁⟩
      exact (hn (hIn (openSegment_eq_image_lineMap ℝ p q ▸ mem_image_of_mem _ hI))).elim
    · intro z hz
      rcases mem_insert_iff.mp hz with rfl | hz
      · exact ⟨left_mem_segment ..,hP⟩
      · have e : z = q := mem_singleton_iff.mp hz
        subst z
        exact ⟨right_mem_segment ..,hQ⟩
  have hEmb : Topology.IsClosedEmbedding
      (fun t : Icc (0 : ℝ) 1 ↦ AffineMap.lineMap p q t.val) := by
    let : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    exact (lineMap_continuous.comp continuous_subtype_val).isClosedEmbedding
      ((lineMap_injective ℝ hpq).comp Subtype.val_injective)
  exact ⟨hFront p (left_mem_segment ..) hP,hFront q (right_mem_segment ..) hQ,
    hIn,hEnds,hEmb,hEmb.isProperMap⟩

end Geometry

/-- The step selecting a compact complementary component in a finite
planar complement can be realized by a proper crosscut together with
its genuine minimum-distance comparison to every other component. -/
public theorem exists_minimizing_properPlanarCrosscut_of_compact_component
    {ι : Type*} [Finite ι] (K : ι → Set ℂ) (hK : ∀ k, IsClosed (K k))
    (hConn : ∀ k, IsConnected (K k)) (hDis : Pairwise (fun i j ↦ Disjoint (K i) (K j)))
    (i : ι) (hCompact : IsCompact (K i)) (hOther : ∃ j, i ≠ j) (hU : IsConnected (⋃ k, K k)ᶜ) :
    let U := (⋃ k, K k)ᶜ
    ∃ (j : ι) (p q : ℂ), i ≠ j ∧ p ∈ K i ∧ q ∈ K j ∧ ProperPlanarCrosscut U p q ∧
      (∀ x ∈ K i, ∀ k : ι, k ≠ i → ∀ y ∈ K k, dist p q ≤ dist x y) := by
  classical
  intro U
  let B := ⋃ k : {k : ι // k ≠ i}, K k.val
  have hB : IsClosed B := isClosed_iUnion_of_finite (fun k ↦ hK k.val)
  have hD : Disjoint (K i) B := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨k,hk⟩ := mem_iUnion.mp hz'
    exact disjoint_left.mp (hDis k.property) hk hz
  obtain ⟨k,hki⟩ := hOther
  obtain ⟨y,hy⟩ := (hConn k).nonempty
  have hBn : B.Nonempty := ⟨y,mem_iUnion.mpr ⟨⟨k,hki.symm⟩,hy⟩⟩
  have hCover : K i ∪ B = ⋃ k, K k := by
    ext z
    constructor
    · rintro (hz | hz)
      · exact mem_iUnion.mpr ⟨i,hz⟩
      · obtain ⟨k,hk⟩ := mem_iUnion.mp hz
        exact mem_iUnion.mpr ⟨k.val,hk⟩
    · intro hz
      obtain ⟨k,hk⟩ := mem_iUnion.mp hz
      by_cases he : k = i
      · exact Or.inl (he ▸ hk)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨k,he⟩,hk⟩)
  obtain ⟨p,hp,q,hq,hpq,hMin⟩ := exists_dist_minimizing_pair_of_isCompact_isClosed hCompact hB
    (hConn i).nonempty hBn hD
  obtain ⟨j,hj⟩ := mem_iUnion.mp hq
  have hG := minimizing_segment_crosscut_geometry hp hq hpq hMin
  dsimp only at hG
  have hStay := isConnected_sdiff_segment_of_compact_closed_crosscut
    hCompact hB hD hp hq (hCover.symm ▸ hU) hG.2.2.1
  have hComp := connectedComponentIn_union_eq_of_closed_disjoint (hK i) hB hD (hConn i) hp
  have hNot : q ∉ connectedComponentIn Uᶜ p := by
    change q ∉ connectedComponentIn ((⋃ k, K k)ᶜ)ᶜ p
    rw [compl_compl,← hCover,hComp]
    exact fun hqI ↦ disjoint_left.mp hD hqI hq
  rw [hCover] at hG hStay
  obtain ⟨hpF,hqF,hIn,hEnds,hEmb,hProp⟩ := hG
  exact ⟨j.val,p,q,j.property.symm,hp,hj,⟨hpq,hpF,hqF,hIn,hEnds,hEmb,hProp,hNot,hStay⟩,
    fun x hx k hk y hy ↦ hMin x hx y (mem_iUnion.mpr ⟨⟨k,hk⟩,hy⟩)⟩

omit [InnerProductSpace ℝ V] in
/-- In a continuous local defining patch, every genuine frontier point
lies in the zero level. Continuity is needed only on that patch. -/
public theorem local_boundary_definingFunction_eq_zero_of_frontier
    {U W : Set V} (hU : IsOpen U) (hW : IsOpen W) {g : V → ℝ}
    (hC : ContinuousOn g W) (hDef : ∀ x ∈ W, x ∈ U ↔ 0 < g x)
    {p : V} (hpW : p ∈ W) (hpF : p ∈ frontier U) : g p = 0 := by
  refine le_antisymm ?_ ?_
  · by_contra! hp
    exact hpF.2 (hU.interior_eq.symm ▸ (hDef p hpW).mpr hp)
  · by_contra! hp
    have hNeg : ∀ᶠ x in 𝓝 p, g x < 0 :=
      (hC.continuousAt (hW.mem_nhds hpW)).eventually_lt continuousAt_const hp
    have hAvoid : ∀ᶠ x in 𝓝 p, x ∉ U := by
      filter_upwards [hNeg,hW.eventually_mem hpW] with x hx hxW hmem
      exact (not_lt_of_ge hx.le) ((hDef x hxW).mp hmem)
    exact (mem_closure_iff_frequently.mp hpF.1) hAvoid

/-- For the left endpoint of the actual planar crosscut, an original
smooth frontier arc and a differentiable positive-side chart suffice
for strictly inward orthogonality once the selected minimization is
retained. Membership in the minimizing component follows locally
from membership in the frontier and disjointness of the other part. -/
public theorem ProperPlanarCrosscut.left_transverse_of_dist_minimum_on_component
    {U A B W : Set ℂ} {p q v : ℂ} (cut : ProperPlanarCrosscut U p q)
    (hU : IsOpen U) (hCover : A ∪ B = Uᶜ) (hB : IsClosed B) (hAB : Disjoint A B)
    (hp : p ∈ A) (hmin : ∀ x ∈ A, dist p q ≤ dist x q)
    {γ : ℝ → ℂ} {s : ℝ} (hγ : HasDerivAt γ v s) (hγs : γ s = p) (hv : v ≠ 0)
    (hFront : ∀ᶠ t in 𝓝 s, γ t ∈ frontier U)
    (hW : IsOpen W) (hpW : p ∈ W) {g : ℂ → ℝ} {L : ℂ →L[ℝ] ℝ}
    (hC : ContinuousOn g W) (hD : HasFDerivAt g L p) (hL : L ≠ 0)
    (hDef : ∀ x ∈ W, x ∈ U ↔ 0 < g x) :
    ⟪q-p,v⟫_ℝ = 0 ∧ L v = 0 ∧ 0 < L (q-p) := by
  have hΓU : ∀ᶠ t in 𝓝 s, γ t ∈ A ∪ B := hFront.mono fun t ht ↦ by
    rw [hCover]
    exact fun h ↦ ht.2 (hU.interior_eq.symm ▸ h)
  have hΓA := eventually_mem_complement_part_of_continuous_curve hB hAB hp
    hγ.continuousAt hγs hΓU
  have hZero := local_boundary_definingFunction_eq_zero_of_frontier hU hW hC hDef hpW cut.left_frontier
  have hγW : ∀ᶠ t in 𝓝 s, γ t ∈ W :=
    hγ.continuousAt.eventually (hW.mem_nhds (hγs.symm ▸ hpW))
  have hLevel : ∀ᶠ t in 𝓝 s, g (γ t) = 0 := by
    filter_upwards [hFront,hγW] with _ ht hwt
    exact local_boundary_definingFunction_eq_zero_of_frontier hU hW hC hDef hwt ht
  exact minimizing_crosscut_transverse_of_smooth_boundary Complex.finrank_real_complex
    cut.distinct cut.inside hmin hγ hγs hv hΓA hD hZero hL hLevel
    ((hW.eventually_mem hpW).mono fun x hx ↦ (hDef x hx).mp)

end LeanGeometry.Ilmanen1995
