module

public import LeanGeometry.Ilmanen1995.AtlasMaterialLabels
public import LeanGeometry.Ilmanen1995.MaterialCutComponents
import all LeanGeometry.Ilmanen1995.AtlasCompactCoverage
import LeanGeometry.Ilmanen1995.AtlasGenusLocalNormalLift
import Mathlib.Tactic.Linarith

/-! # Material coverage by a relatively closed lifted region -/

namespace LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData

open Filter Function Set MeasureTheory Topology ProperImmersedSurfaceSlice
open scoped ContDiff Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)

/-- The image of a neighbourhood in a single chart meets every sufficiently
small sphere around the value of its central point. -/
private theorem hits_all_small_spheres {O : Set D.atlas.manifold}
    (ho : IsOpen O) {q : D.atlas.manifold} (hq : q ∈ O) {p : E}
    (he : D.atlas.immersion q = p) {i : D.atlas.ι}
    (hi : q ∈ range (D.atlas.ιMap i)) :
    ∃ R > 0, ∀ r ∈ Ioo (0 : ℝ) R, ∃ z ∈ O, dist (D.atlas.immersion z) p = r := by
  obtain ⟨a, rfl⟩ := hi
  rw [D.atlas.immersion_comp_ιMap] at he
  let N := Subtype.val '' (D.atlas.ιMap i ⁻¹' O)
  have hN : IsOpen N := (D.atlas.isOpen_V i).isOpenMap_subtype_val _
    (ho.preimage (D.atlas.ιMap_continuous i))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (hN.mem_nhds (show a.val ∈ N from ⟨a, hq, rfl⟩))
  have hsub : Metric.ball a.val δ ⊆ D.atlas.V i := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := hδsub hx
    exact u.property
  obtain ⟨b, hb, hne⟩ := (((Metric.isOpen_ball.eventually_mem
    (Metric.mem_ball_self (x := a.val) hδ)).filter_mono
      (nhdsWithin_le_nhds (s := {a.val}ᶜ))).and self_mem_nhdsWithin).exists
  have hd : 0 < dist (D.atlas.G i b) p := by
    apply dist_pos.mpr
    intro h
    have hp := congrArg (D.atlas.p i) (h.trans he.symm)
    rw [(D.atlas.chart i).2.2.2.1 b (hsub hb), (D.atlas.chart i).2.2.2.1 a.val a.property] at hp
    exact hne hp
  refine ⟨_, hd, fun r hr ↦ ?_⟩
  have hdist : ContinuousOn (fun x ↦ dist (D.atlas.G i x) p) (Metric.ball a.val δ) :=
    (show Continuous (fun y : E ↦ dist y p) from continuous_id.dist continuous_const).comp_continuousOn
      ((D.atlas.smooth i).continuousOn.mono hsub)
  obtain ⟨x, hx, hxr⟩ := (convex_ball a.val δ).isPreconnected.intermediate_value
    (Metric.mem_ball_self hδ) hb hdist
    (show r ∈ Icc (dist (D.atlas.G i a.val) p) (dist (D.atlas.G i b) p) from
      ⟨by rw [he, dist_self]; exact hr.1.le, hr.2.le⟩)
  obtain ⟨u, hu, rfl⟩ := hδsub hx
  exact ⟨D.atlas.ιMap i u, hu, by rw [D.atlas.immersion_comp_ιMap]; exact hxr⟩

private theorem exists_point_off_balls {O : Set D.atlas.manifold}
    (ho : IsOpen O) {q : D.atlas.manifold} (hq : q ∈ O) {p : E}
    (he : D.atlas.immersion q = p) {i : D.atlas.ι}
    (hi : q ∈ range (D.atlas.ιMap i)) {a : ℝ} (ha : 0 < a) :
    ∃ η > 0, ∀ {ι : Type} (t : Finset ι) (z : ι → E) (s : ι → ℝ),
      (∀ j ∈ t, 0 ≤ s j) → (∑ j ∈ t, 2 * s j) < η →
      ∃ w ∈ O, D.atlas.immersion w ∈ Metric.ball p a ∧
        D.atlas.immersion w ∉ ⋃ j ∈ t, Metric.closedBall (z j) (s j) := by
  obtain ⟨R, hR, hmeet⟩ := D.hits_all_small_spheres ho hq he hi
  have hmin := lt_min hR ha
  refine ⟨min R a / 1000, by linarith, ?_⟩
  intro ι t z s hs hsum
  rw [← Finset.mul_sum] at hsum
  obtain ⟨r, hr, havoid⟩ := exists_radius_avoiding_closedBalls p hmin t z s hs (by linarith)
  have hpos : 0 < r := by linarith [hr.1]
  obtain ⟨w, hw, hw'⟩ := hmeet r ⟨hpos, by linarith [min_le_left R a, hr.2]⟩
  refine ⟨w, hw, Metric.mem_ball.mpr (by linarith [min_le_right R a, hr.2]), ?_⟩
  intro hm
  obtain ⟨j, hj, hwj⟩ := mem_iUnion₂.mp hm
  exact Set.disjoint_left.mp (havoid j hj) (Metric.mem_sphere.mpr hw') hwj

variable {J : Type*} {U : Set E} (O : J → Set D.atlas.manifold) (label : J → D.atlas.ι)

/-- Near a fixed point of a fiber, a sufficiently accurate lift avoiding
a family of small ambient balls must meet the specified material sheet.
Its label can come from any of the charts covering the point. -/
private theorem exists_sheet_hit
    (ho : ∀ j, IsOpen (O j)) (hcov : D.atlas.immersion ⁻¹' U ⊆ ⋃ j, O j)
    (hsub : ∀ j, O j ⊆ range (D.atlas.ιMap (label j)))
    {p : E} {a : ℝ} (ha : 0 < a) (hu : Metric.ball p a ⊆ U)
    {q : D.atlas.manifold} (hq : D.atlas.immersion q = p)
    (i : D.atlas.ι) (hi : q ∈ range (D.atlas.ιMap i)) :
    ∃ δ > 0, ∀ᶠ k in atTop, let X := S (D.diag k)
      ∀ (B : Set M) {ι : Type} (t : Finset ι) (z : ι → E) (s : ι → ℝ),
        (∀ j ∈ t, 0 ≤ s j) → (∑ j ∈ t, 2 * s j) < δ →
        (∀ j, ∀ w ∈ O j, D.atlas.immersion w ∈ U →
          D.atlas.immersion w ∉ ⋃ v ∈ t, Metric.closedBall (z v) (s v) →
          ∃ x ∈ B, x ∈ D.compSet (label j) k ∧ dist (X.position x) (D.atlas.immersion w) < δ) →
        ∃ x ∈ B, x ∈ D.compSet i k ∧ X.position x ∈ Metric.ball p a := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov (show D.atlas.immersion q ∈ U by
    rw [hq]; exact hu (Metric.mem_ball_self ha)))
  have hO : p ∈ D.atlas.O (label j) i := by
    obtain ⟨b, hb⟩ := hsub j hj
    obtain ⟨b', hb'⟩ := hi
    have h := ((D.atlas.ιMap_eq_iff _ _ _ _).mp (hb.trans hb'.symm)).2
    rwa [← D.atlas.immersion_comp_ιMap, hb, hq] at h
  obtain ⟨_, d, hd, _, hev⟩ := (D.O_iff_local_eq (label j) i p).mp hO
  let ρ := min (a / 2) (d / 2)
  have hρ : 0 < ρ := lt_min (half_pos ha) (half_pos hd)
  obtain ⟨η, hη, hhit⟩ := D.exists_point_off_balls (ho j) hj hq hi hρ
  refine ⟨min ρ η, lt_min hρ hη, ?_⟩
  filter_upwards [hev] with k hk
  intro X B ι t z s hs hsum hlift
  obtain ⟨w, hw, hwp, hoff⟩ := hhit t z s hs (hsum.trans_le (min_le_right _ _))
  have hρa : ρ ≤ a / 2 := min_le_left _ _
  have hρd : ρ ≤ d / 2 := min_le_right _ _
  obtain ⟨x, hx, hxj, hdist⟩ := hlift j w hw
    (hu (Metric.ball_subset_ball (by linarith : ρ ≤ a) hwp)) hoff
  have hxp : dist (X.position x) p < ρ + ρ :=
    (dist_triangle _ (D.atlas.immersion w) _).trans_lt
      (add_lt_add (hdist.trans_le (min_le_left _ _)) (Metric.mem_ball.mp hwp))
  have hxi : x ∈ D.compSet i k ∩ X.position ⁻¹' Metric.ball p d := by
    unfold X
    rw [← hk]
    exact ⟨hxj, Metric.mem_ball.mpr (by linarith)⟩
  exact ⟨x, hx, hxi.1, Metric.mem_ball.mpr (by linarith)⟩

variable [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k_seq t_seq : ℕ → ℝ}
    {Λ : Measure E} {A : Set E} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C : ℝ} {H : ℝ → ℝ}

/-- On a fixed small ball about a regular point, the labeled regular cut
has no additional material components. Relative closedness turns one hit
in each component into coverage of the full preimage of the ball. -/
private theorem exists_local_coverage
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k_seq t_seq S W (ν (-1)) Λ C H)
    {p : E} (hp : p ∈ (ν (-1)).support \ Q) {n : ℕ}
    (hθ : θ p = n) (hcuts : HasNestedMaterialCuts (S ∘ D.diag) p n)
    (hU : IsOpen U) (hpU : p ∈ U)
    (ho : ∀ j, IsOpen (O j)) (hcov : D.atlas.immersion ⁻¹' U ⊆ ⋃ j, O j)
    (hsub : ∀ j, O j ⊆ range (D.atlas.ιMap (label j))) :
    ∃ a > 0, ∃ δ > 0, ∀ᶠ k in atTop, let X := S (D.diag k)
      ∀ B : Set M, IsOpen B → IsOpen (X.position ⁻¹' U \ B) →
      ∀ {ι : Type} (t : Finset ι) (z : ι → E) (s : ι → ℝ),
        (∀ j ∈ t, 0 ≤ s j) → (∑ j ∈ t, 2 * s j) < δ →
        (∀ j, ∀ w ∈ O j, D.atlas.immersion w ∈ U →
          D.atlas.immersion w ∉ ⋃ v ∈ t, Metric.closedBall (z v) (s v) →
          ∃ x ∈ B, x ∈ D.compSet (label j) k ∧ dist (X.position x) (D.atlas.immersion w) < δ) →
        X.position ⁻¹' Metric.ball p a ⊆ B := by
  obtain ⟨i, hi, _, hlab⟩ := D.exists_fiber_material_labels h hsel hp hθ hcuts
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hpU)
  obtain ⟨a, he, ha⟩ := (hlab.and (Ioo_mem_nhdsGT (half_pos hR))).exists
  have haU : Metric.ball p a ⊆ U := (Metric.ball_subset_ball (by linarith [ha.2])).trans hRU
  let L := ↥(D.atlas.immersion ⁻¹' {p})
  let : Finite L := (D.atlas.fiber_finite_and_card_eq _ (D.fiber_finite _ hp)).1.to_subtype
  choose b hb he' using fun q : L ↦ D.exists_sheet_hit O label ho hcov hsub ha.1 haU
    (q := q.val) q.property (i q) (hi q).1
  have hsmall (q : L) : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < b q :=
    (eventually_lt_nhds (hb q)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hd⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from
    self_mem_nhdsWithin).and (eventually_all.mpr hsmall)).exists
  refine ⟨a, ha.1, δ, hδ, ?_⟩
  filter_upwards [he, eventually_all.mpr he'] with k hk hhits
  intro X B hB hrel ι t z s hs hsum hlift x hx
  obtain ⟨r, hr⟩ := hk.1
  obtain ⟨e, _, hec⟩ := hk.2 r hr
  let K := X.position ⁻¹' Metric.closedBall p r
  have hxK : x ∈ K := Metric.ball_subset_closedBall (Metric.ball_subset_ball hr.1.1.le hx)
  let c := ConnectedComponents.mk (⟨x, hxK⟩ : K)
  let q := e c
  have hinhit := hhits q B t z s hs (hsum.trans (hd q))
  obtain ⟨v, hv, hvi, hvp⟩ := hinhit (fun j w hw hU' hoff ↦ by
    obtain ⟨v, hv, hvi, hdist⟩ := hlift j w hw hU' hoff
    exact ⟨v, hv, hvi, hdist.trans (hd q)⟩)
  have hvc : v ∈ materialComponent c := by
    rw [hec]
    exact ⟨hvi, Metric.ball_subset_closedBall (Metric.ball_subset_ball hr.1.1.le hvp)⟩
  have hxc : x ∈ materialComponent c := ⟨⟨x, hxK⟩, rfl, rfl⟩
  have hsubU : materialComponent c ⊆ X.position ⁻¹' U := by
    rw [hec]
    exact inter_subset_right.trans (preimage_mono
      ((Metric.closedBall_subset_ball (by linarith [hr.1.2, ha.2])).trans hRU))
  by_contra hn
  have hcover : materialComponent c ⊆ B ∪ (X.position ⁻¹' U \ B) :=
    fun w hw ↦ or_iff_not_imp_left.mpr (fun hn' ↦ ⟨hsubU hw, hn'⟩)
  obtain ⟨_, _, hwin, _, hwout⟩ := (hr.2.2.1.isPathConnected_materialComponent c).isConnected.2
    _ _ hB hrel hcover ⟨v, hvc, hv⟩ ⟨x, hxc, hsubU hxc, hn⟩
  exact hwout hwin

/-- For a compact window off the concentration set, a labeled lift with small
displacement and a small total diameter of omitted balls meets every relevant
material component. Every open material set containing that lift and relatively
closed over the ambient neighbourhood therefore covers the entire compact cut.

The chart neighborhoods are fixed before choosing the error bounds. Only
finitely many of them are used, even for an infinite indexing type. -/
public theorem exists_material_surjectivity
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k_seq t_seq S W (ν (-1)) Λ C H)
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    {K : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hUQ : U ⊆ Qᶜ)
    (O : J → Set D.atlas.manifold) (label : J → D.atlas.ι)
    (ho : ∀ j, IsOpen (O j)) (hcov : D.atlas.immersion ⁻¹' U ⊆ ⋃ j, O j)
    (hsub : ∀ j, O j ⊆ range (D.atlas.ιMap (label j))) :
    ∃ ζ > 0, ∃ η > 0, ∀ᶠ k in atTop, let X := S (D.diag k)
      ∀ B : Set M, IsOpen B → IsOpen (X.position ⁻¹' U \ B) →
      ∀ (V : Set D.atlas.manifold) (Φ : D.atlas.manifold → M), Φ '' V ⊆ B →
        (∀ j, ∀ w ∈ V ∩ O j, Φ w ∈ D.compSet (label j) k) →
        (∀ w ∈ V, dist (X.position (Φ w)) (D.atlas.immersion w) < ζ) →
      ∀ {ι : Type} (t : Finset ι) (z : ι → E) (s : ι → ℝ),
        (∀ j ∈ t, 0 ≤ s j) → (∑ j ∈ t, 2 * s j) < η →
        (∀ w, D.atlas.immersion w ∈ U →
          D.atlas.immersion w ∉ ⋃ v ∈ t, Metric.closedBall (z v) (s v) → w ∈ V) →
        X.position ⁻¹' K ⊆ B := by
  classical
  let L := K ∩ (ν (-1)).support
  have hL : IsCompact L := hK.inter_right Measure.isClosed_support
  have hp (p : L) : p.val ∈ (ν (-1)).support \ Q := ⟨p.property.2, hUQ (hKU p.property.1)⟩
  choose n _ hn hcuts using fun p : L ↦ hnested _ (hp p)
  choose a ha δ hδ he using fun p : L ↦ D.exists_local_coverage O label h hsel
    (hp p) (hn p) (hcuts p) hU (hKU p.property.1) ho hcov hsub
  let N (p : L) := Metric.ball p.val (a p)
  have hcover : L ⊆ ⋃ p, N p :=
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (ha _)⟩
  obtain ⟨F₀, hF₀⟩ := hL.elim_finite_subcover N (fun _ ↦ Metric.isOpen_ball) hcover
  have hsmall (p : L) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < δ p :=
    (eventually_lt_nhds (hδ p)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hε'⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
    (F₀.eventually_all.mpr fun p _ ↦ hsmall p)).exists
  refine ⟨ε, hε, ε, hε, ?_⟩
  have hN : IsOpen (⋃ p ∈ F₀, N p) := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  filter_upwards [D.eventually_in_open hsel hK hN hF₀,
    F₀.eventually_all.mpr fun p _ ↦ he p] with k hnear hk
  intro X B hB hrel V Φ hΦ hlabel hdist ι t z s hs hsum hV x hx
  obtain ⟨p, hpF, hxp⟩ := mem_iUnion₂.mp (hnear x hx)
  refine hk p hpF B hB hrel t z s hs (hsum.trans (hε' p hpF)) ?_ hxp
  intro j w hw hwu hoff
  have hwV := hV w hwu hoff
  exact ⟨Φ w, hΦ ⟨w, hwV, rfl⟩, hlabel j w ⟨hwV, hw⟩, (hdist w hwV).trans (hε' p hpF)⟩

end LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData
