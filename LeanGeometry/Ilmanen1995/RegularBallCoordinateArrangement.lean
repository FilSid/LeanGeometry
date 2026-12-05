module

public import LeanGeometry.Ilmanen1995.FixedLevelTransverseSelection
public import LeanGeometry.Ilmanen1995.CoordinateBallScores
public import LeanGeometry.Ilmanen1995.ArrangementFrontierCells
public import LeanGeometry.Ilmanen1995.MaterialFaceCrosscutChain
public import LeanGeometry.Ilmanen1995.TransverseCircleCuts

/-! # Coordinate disks and actual crosscuts of a fixed regular ball cut -/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set SignType
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An actual disk cover of the fixed closed material cut, with regular
circle equations, the boundary equation and their common crossings.
The boundary is indexed by `none`; the other indices are coordinate disks. -/
public structure RegularBallCoordinateArrangement
    (S : ProperImmersedSurfaceSlice M E) (y : E) (r : ℝ) where
  n : ℕ
  chartIndex : Fin n → ℕ
  center : Fin n → ℂ
  radius : Fin n → ℝ
  radius_pos : ∀ i, 0 < radius i
  target : ∀ i, Metric.closedBall (center i) (radius i) ⊆
    (materialComplexChart (S.charts (chartIndex i))).target
  cover : S.position ⁻¹' Metric.closedBall y r ⊆ ⋃ i,
    (materialComplexChart (S.charts (chartIndex i))).symm '' Metric.ball (center i) (radius i)
  score : Option (Fin n) → M → ℝ
  boundary_score : ∀ x, score none x = ‖S.position x - y‖ ^ 2 - r ^ 2
  circle : ∀ i, {x | score (some i) x = 0} =
    (materialComplexChart (S.charts (chartIndex i))).symm '' Metric.sphere (center i) (radius i)
  continuous_score : ∀ i, Continuous (score i)
  smooth_score : ∀ i j, ContDiffOn ℝ 1 (score i ∘ S.inverse j) (S.charts j).target
  regular : ∀ j x, x ∈ (S.charts j).source → ∀ i, score i x = 0 →
    fderiv ℝ (score i ∘ S.inverse j) (S.charts j x) ≠ 0
  crossing : ∀ j x, x ∈ (S.charts j).source → ∀ i k, i ≠ k → score i x = 0 → score k x = 0 →
    LinearIndependent ℝ ![fderiv ℝ (score i ∘ S.inverse j) (S.charts j x),
      fderiv ℝ (score k ∘ S.inverse j) (S.charts j x)]
  no_triple : ∀ x i j k, i ≠ j → i ≠ k → j ≠ k → score i x = 0 → score j x = 0 → score k x ≠ 0

namespace RegularBallCoordinateArrangement

variable {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}

/-- The full material graph used in the cut: the cutting level and all
coordinate circles, including their actual intersections. -/
@[expose] public def graph (D : RegularBallCoordinateArrangement S y r) : Set M :=
  ⋃ i, {x | D.score i x = 0}

omit [T2Space M] in
public theorem isClosed_graph (D : RegularBallCoordinateArrangement S y r) : IsClosed D.graph :=
  isClosed_iUnion_of_finite fun i ↦ isClosed_eq (D.continuous_score i) continuous_const

/-- Every coordinate disk's physical frontier belongs to the graph. -/
public theorem frontier_disk_subset_graph (D : RegularBallCoordinateArrangement S y r) (i : Fin D.n) :
    frontier ((materialComplexChart (S.charts (D.chartIndex i))).symm ''
      Metric.ball (D.center i) (D.radius i)) ⊆ D.graph := by
  rw [(closure_frontier_material_coordinate_ball _ _ (D.radius_pos i) (D.target i)).2,
    ← D.circle i]
  exact subset_iUnion (fun k ↦ {x | D.score k x = 0}) (some i)

omit [T2Space M] in
/-- The graph is exactly the fixed material sphere together with the
physical coordinate circles. It includes neither filled disks nor
additional fibers of the auxiliary scalar scores. -/
public theorem graph_eq_boundary_union_circles (D : RegularBallCoordinateArrangement S y r)
    (hr : 0 ≤ r) : D.graph = S.position ⁻¹' Metric.sphere y r ∪ ⋃ i,
      (materialComplexChart (S.charts (D.chartIndex i))).symm '' Metric.sphere (D.center i) (D.radius i) := by
  have hZero (x : M) : D.score none x = 0 ↔ x ∈ S.position ⁻¹' Metric.sphere y r := by
    change D.score none x = 0 ↔ S.position x ∈ Metric.sphere y r
    rw [D.boundary_score,sub_eq_zero,Metric.mem_sphere,dist_eq_norm,sq_eq_sq₀ (norm_nonneg _) hr]
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    cases i with
    | none => exact Or.inl ((hZero x).mp hi)
    | some i => exact Or.inr (mem_iUnion.mpr ⟨i,D.circle i ▸ hi⟩)
  · rintro (h | h)
    · exact mem_iUnion.mpr ⟨none,(hZero x).mpr h⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨some i,(D.circle i).symm ▸ hi⟩

omit [T2Space M] in
/-- All pieces of the physical graph have compact carrier. The sphere
uses properness of the material position. -/
public theorem isCompact_graph [FiniteDimensional ℝ E]
    (D : RegularBallCoordinateArrangement S y r) (hr : 0 ≤ r) : IsCompact D.graph := by
  rw [D.graph_eq_boundary_union_circles hr]
  apply (S.proper.isCompact_preimage (isCompact_sphere _ _)).union
  apply isCompact_iUnion
  intro i
  exact (isCompact_sphere _ _).image_of_continuousOn
    (((materialComplexChart (S.charts (D.chartIndex i))).continuousOn_symm).mono
      (Metric.sphere_subset_closedBall.trans (D.target i)))

end RegularBallCoordinateArrangement

namespace ProperImmersedSurfaceSlice

variable [SecondCountableTopology M] [BorelSpace M] [Nonempty M] [FiniteDimensional ℝ E]

set_option maxHeartbeats 1600000 in
/-- Construct the finite coordinate disk arrangement of a prescribed
regular radius. Candidate disks come from the actual charts and can be
enlarged to transverse radii while preserving their cover. The radius
of the material ball is fixed, and the actual scores retain their
second derivatives in the material atlas. -/
public theorem exists_coordinateArrangement_of_regular_ball_with_C2_scores
    (S : ProperImmersedSurfaceSlice M E) (y : E) (r : ℝ)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x - y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0) :
    ∃ D : RegularBallCoordinateArrangement S y r, ∀ i j,
      ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target := by
  classical
  let K := S.position ⁻¹' Metric.closedBall y r
  let g (x : M) := ‖S.position x - y‖ ^ 2
  have hK : IsCompact K := S.proper.isCompact_preimage (isCompact_closedBall y r)
  have hGC : Continuous g := (S.proper.continuous.sub continuous_const).norm.pow 2
  have hG₂ (j : ℕ) : ContDiffOn ℝ 2 (g ∘ S.inverse j) (S.charts j).target :=
    ((S.smooth j).sub contDiffOn_const).norm_sq ℝ
  have hG₁ (j : ℕ) := (hG₂ j).of_le (show (1 : ℕ∞ω) ≤ 2 by decide)
  obtain ⟨B,hB⟩ := S.exists_regularMaterialScalarLevel_at g hGC.measurable hG₂ (r^2) hReg
  obtain ⟨n,idx,c,a,b,R,hCover,hS⟩ := exists_finite_coordinateBallScore_cover
    S.charts S.inverse S.inverse_eq S.transitions S.cover hK
  let e (i : Fin n) := materialComplexChart (S.charts (idx i))
  let f (i : Fin n) := coordinateBallScore (e i) (c i) (b i) (R i)
  have ha (i : Fin n) := (hS i).1
  have hAb (i : Fin n) := (hS i).2.1
  have hb (i : Fin n) := (ha i).trans (hAb i)
  have hF₂ (i : Fin n) (j : ℕ) := (hS i).2.2.2.2.2.1 j
  have hF₁ (i : Fin n) (j : ℕ) := (hF₂ i j).of_le (show (1 : ℕ∞ω) ≤ 2 by decide)
  obtain ⟨L,hWin,hRegL,hFixed,hPair,hTriple⟩ := S.exists_transverse_levels_with_fixed_level B f
    (fun i ↦ (hS i).2.2.2.2.1) hF₂ (fun i ↦ (a i)^2) (fun i ↦ (b i)^2)
    (fun i ↦ (sq_lt_sq₀ (ha i).le (hb i).le).mpr (hAb i))
  let ρ (i : Fin n) := Real.sqrt (L i).value
  have hv (i : Fin n) : 0 ≤ (L i).value := (sq_nonneg (a i)).trans (hWin i).1.le
  have hρ (i : Fin n) : (ρ i)^2 = (L i).value := Real.sq_sqrt (hv i)
  have hρBounds (i : Fin n) : ρ i ∈ Ioo (a i) (b i) := by
    have hl := (hWin i).1
    have hr := (hWin i).2
    rw [← hρ i] at hl hr
    exact ⟨(sq_lt_sq₀ (ha i).le (Real.sqrt_nonneg _)).mp hl,
      (sq_lt_sq₀ (Real.sqrt_nonneg _) (hb i).le).mp hr⟩
  have hρR (i : Fin n) : ρ i ≤ R i := ((hρBounds i).2.trans (hS i).2.2.1).le
  let H : Option (Fin n) → M → ℝ := fun k x ↦ match k with
    | none => g x - r^2
    | some i => f i x - (L i).value
  have hRep (j : ℕ) (x : M) (hx : x ∈ (S.charts j).source) : S.inverse j (S.charts j x) = x :=
    (S.inverse_eq j ((S.charts j).map_source hx)).trans ((S.charts j).left_inv hx)
  have hCL (j : ℕ) (x : M) (hx : x ∈ (S.charts j).source) (i k : Fin n) (hik : i < k)
      (hi : f i x = (L i).value) (hk : f k x = (L k).value) :
      LinearIndependent ℝ ![fderiv ℝ (f i ∘ S.inverse j) (S.charts j x),
        fderiv ℝ (f k ∘ S.inverse j) (S.charts j x)] := by
    have hz := (S.charts j).map_source hx
    have hd := ((hF₁ i j).contDiffAt ((S.charts j).open_target.mem_nhds hz)).differentiableAt_one
    exact (L i).linearIndependent_fderiv_pair_at_intersection_of_transverse (f k) (hF₁ k)
      (hPair i k hik).1 hz hd (by rwa [hRep j x hx]) (by rwa [hRep j x hx])
  have hCB (j : ℕ) (x : M) (hx : x ∈ (S.charts j).source) (i : Fin n)
      (hr : g x = r^2) (hi : f i x = (L i).value) :
      LinearIndependent ℝ ![fderiv ℝ (g ∘ S.inverse j) (S.charts j x),
        fderiv ℝ (f i ∘ S.inverse j) (S.charts j x)] := by
    have hz := (S.charts j).map_source hx
    have hd := ((hG₁ j).contDiffAt ((S.charts j).open_target.mem_nhds hz)).differentiableAt_one
    exact B.linearIndependent_fderiv_pair_at_intersection_of_transverse (f i) (hF₁ i)
      (hFixed i) hz hd (by rw [hRep j x hx,hB]; exact hr) (by rwa [hRep j x hx])
  have hAll (x : M) (i j k : Fin n) (hij : i < j) (hjk : j < k)
      (hi : f i x = (L i).value) (hj : f j x = (L j).value) (hk : f k x = (L k).value) : False :=
    disjoint_left.mp (hTriple i j k hij hjk) ⟨hi,hj⟩ hk
  have hAB (x : M) (i j : Fin n) (hij : i ≠ j)
      (hg : g x = r^2) (hi : f i x = (L i).value) (hj : f j x = (L j).value) : False := by
    have hg' : g x = B.value := hB.symm ▸ hg
    rcases lt_or_gt_of_ne hij with h | h
    · exact disjoint_left.mp (hPair i j h).2 ⟨hg',hi⟩ hj
    · exact disjoint_left.mp (hPair j i h).2 ⟨hg',hj⟩ hi
  refine ⟨⟨n,idx,c,ρ,fun i ↦ (ha i).trans (hρBounds i).1,fun i ↦
    (Metric.closedBall_subset_closedBall (hρR i)).trans (hS i).2.2.2.1,?_,H,fun _ ↦ rfl,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · exact hCover.trans (iUnion_mono fun i ↦ image_mono (Metric.ball_subset_ball (hρBounds i).1.le))
  · intro i
    rw [show {x | H (some i) x = 0} = {x | f i x = (ρ i)^2} from by
      ext x; rw [mem_ofPred_eq,mem_ofPred_eq,hρ i]; exact sub_eq_zero]
    exact (hS i).2.2.2.2.2.2.2.2 _ ⟨Real.sqrt_nonneg _,(hρBounds i).2.le⟩ |>.2.2
  · intro i
    cases i
    · exact hGC.sub continuous_const
    · exact (hS _).2.2.2.2.1.sub continuous_const
  · intro i j
    cases i
    · exact (hG₁ j).sub contDiffOn_const
    · exact (hF₁ _ j).sub contDiffOn_const
  · intro j x hx i hi
    cases i
    · simpa only [H,comp_def,fderiv_sub_const] using hReg j x hx (sub_eq_zero.mp hi)
    · simpa only [H,comp_def,fderiv_sub_const] using hRegL _ j x hx (sub_eq_zero.mp hi)
  · intro j x hx i k hik hi hk
    cases i <;> cases k
    · exact (hik rfl).elim
    · simpa only [H,comp_def,fderiv_sub_const] using hCB j x hx _ (sub_eq_zero.mp hi) (sub_eq_zero.mp hk)
    · simpa only [H,comp_def,fderiv_sub_const] using LinearIndependent.pair_symm_iff.mp
        (hCB j x hx _ (sub_eq_zero.mp hk) (sub_eq_zero.mp hi))
    · have hn : _ ≠ _ := fun h ↦ hik (congrArg Option.some h)
      rcases lt_or_gt_of_ne hn with h | h
      · simpa only [H,comp_def,fderiv_sub_const] using hCL j x hx _ _ h (sub_eq_zero.mp hi) (sub_eq_zero.mp hk)
      · simpa only [H,comp_def,fderiv_sub_const] using LinearIndependent.pair_symm_iff.mp
          (hCL j x hx _ _ h (sub_eq_zero.mp hk) (sub_eq_zero.mp hi))
  · intro x i j k hij hik hjk hi hj hk
    cases i <;> cases j <;> cases k <;> simp_all only [H,sub_eq_zero,ne_eq,Option.some.injEq]
    case none.some.some => exact hAB x _ _ hjk hi hj hk
    case some.none.some => exact hAB x _ _ hik hj hi hk
    case some.some.none => exact hAB x _ _ hij hk hi hj
    case some.some.some i j k =>
      rcases lt_or_gt_of_ne hij with h | h
      · rcases lt_or_gt_of_ne hjk with hk' | hk'
        · exact hAll x i j k h hk' hi hj hk
        · rcases lt_or_gt_of_ne hik with hik' | hik'
          · exact hAll x i k j hik' hk' hi hk hj
          · exact hAll x k i j hik' h hk hi hj
      · rcases lt_or_gt_of_ne hik with hk' | hk'
        · exact hAll x j i k h hk' hj hi hk
        · rcases lt_or_gt_of_ne hjk with hjk' | hjk'
          · exact hAll x j k i hjk' hk' hj hk hi
          · exact hAll x k j i hjk' h hk hj hi
  · intro i j
    cases i
    · exact (hG₂ j).sub contDiffOn_const
    · exact (hF₂ _ j).sub contDiffOn_const

/-- Construct the finite coordinate disk arrangement of a prescribed
regular radius. Candidate disks come from the actual charts and can be
enlarged to transverse radii while preserving their cover. The radius
of the material ball is fixed, and no orientation is used. -/
public theorem exists_coordinateArrangement_of_regular_ball
    (S : ProperImmersedSurfaceSlice M E) (y : E) (r : ℝ)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x - y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0) :
    Nonempty (RegularBallCoordinateArrangement S y r) := by
  obtain ⟨D,_⟩ := S.exists_coordinateArrangement_of_regular_ball_with_C2_scores y r hReg
  exact ⟨D⟩

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
