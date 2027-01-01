module

public import LeanGeometry.Ilmanen1995.AtlasMaterialCoverage
public import LeanGeometry.Ilmanen1995.MaterialComponents
import all LeanGeometry.Ilmanen1995.AtlasMaterialCoverage
import Mathlib.Tactic.Linarith

/-! # Labeling every sufficiently small covering cut on the atlas diagonal

For Ilmanen (1995), Theorem 1, pp. 23–25, the fiber of the limiting immersion labels
the material components of each eligible cut. The representing charts are chosen
before the scale, the slice index and the final cut radius.
-/

namespace LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData

open Filter Function Set MeasureTheory Topology ProperImmersedSurfaceSlice
open scoped ContDiff Manifold

/-- A clopen partition with exactly as many nonempty parts as connected components
must consist of the components themselves. The ambient sets may extend beyond `K`. -/
private theorem labels_of_clopen_partition {X J : Type*} [TopologicalSpace X] {K : Set X}
    [Finite J] [Finite (ConnectedComponents K)] (U : J → Set X)
    (hU : ∀ j, IsClopen ((↑) ⁻¹' U j : Set K))
    (hhit : ∀ j, (U j ∩ K).Nonempty) (hcover : ∀ x ∈ K, ∃! j, x ∈ U j)
    (hcard : Nat.card (ConnectedComponents K) = Nat.card J) :
    ∃ e : ConnectedComponents K ≃ J,
      (∀ c j, materialComponent c ⊆ U j ↔ e c = j) ∧
      ∀ c, materialComponent c = U (e c) ∩ K := by
  have hlabel (c : ConnectedComponents K) :
      ∃ i, ∀ j, materialComponent c ⊆ U j ↔ i = j := by
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨i,hi,hu⟩ := hcover x.val x.property
    refine ⟨i, fun j ↦ ⟨fun hj ↦ (hu j (hj ⟨x,rfl,rfl⟩)).symm, ?_⟩⟩
    rintro rfl
    rw [materialComponent, connectedComponents_preimage_singleton]
    exact image_subset_iff.mpr ((hU i).connectedComponent_subset (show x.val ∈ U i from hi))
  choose f hf using hlabel
  have hpoint (x : K) (j : J) (hx : x.val ∈ U j) : f (ConnectedComponents.mk x) = j :=
    (hcover x.val x.property).unique ((hf _ _).mpr rfl ⟨x,rfl,rfl⟩) hx
  let := Fintype.ofFinite (ConnectedComponents K)
  let := Fintype.ofFinite J
  have hb : Bijective f := by
    apply (Fintype.bijective_iff_surjective_and_card f).mpr
    refine ⟨?_,by simpa only [Nat.card_eq_fintype_card] using hcard⟩
    intro j
    obtain ⟨x,hx,hK⟩ := hhit j
    exact ⟨ConnectedComponents.mk (⟨x,hK⟩ : K),hpoint ⟨x,hK⟩ j hx⟩
  refine ⟨Equiv.ofBijective f hb,hf,fun c ↦ Subset.antisymm ?_ ?_⟩
  · refine subset_inter ((hf _ _).mpr rfl) ?_
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  · rintro x ⟨hx,hK⟩
    exact ⟨⟨x,hK⟩,hb.1 (hpoint ⟨x,hK⟩ (f c) hx),rfl⟩

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M]
    [IsManifold IP ∞ M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k_seq t_seq : ℕ → ℝ}
    {Λ : Measure E} {A : Set E} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C : ℝ} {B : ℝ → ℝ}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)

/-- At a regular point, choose a chart for each point of the fiber. On the given
diagonal, for every sufficiently small scale, cuts exist on a common tail and every
eligible cut has exactly one component in each represented sheet. -/
public theorem exists_fiber_material_labels
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k_seq t_seq S W (ν (-1)) Λ C B)
    {p : E} (hp : p ∈ (ν (-1)).support \ Q) {n : ℕ}
    (hθ : θ p = n) (hcuts : HasNestedMaterialCuts (S ∘ D.diag) p n) :
    ∃ i : ↥(D.atlas.immersion ⁻¹' {p}) → D.atlas.ι,
      (∀ q, q.val ∈ range (D.atlas.ιMap (i q)) ∧ p ∈ D.atlas.D (i q) ∩ D.atlas.U (i q)) ∧
      (Pairwise fun q q' ↦ p ∉ D.atlas.O (i q) (i q')) ∧
      ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ k in atTop,
        (∃ r, (S (D.diag k)).IsCoveringMaterialCut p a r n) ∧
        ∀ r, (S (D.diag k)).IsCoveringMaterialCut p a r n →
          let K := (S (D.diag k)).position ⁻¹' Metric.closedBall p r
          ∃ e : ConnectedComponents K ≃ ↥(D.atlas.immersion ⁻¹' {p}),
            (∀ c q, materialComponent c ⊆ D.compSet (i q) k ↔ e c = q) ∧
            ∀ c, materialComponent c = D.compSet (i (e c)) k ∩ K := by
  obtain ⟨i,hi,hsep,ρ,hρ,hU,hcov⟩ := D.exists_fiber_material_cover h hsel hp
  obtain ⟨hf,hcard⟩ :=
    D.atlas.fiber_multiplicity_eq_density (D.fiber_finite p hp) (D.fiber_mult p hp)
  let := hf.to_subtype
  have hn : Nat.card ↥(D.atlas.immersion ⁻¹' {p}) = n := by exact_mod_cast hcard.trans hθ
  have hpart (q) : ∀ᶠ k in atTop, IsClosed (D.compSet (i q) k) ∧
      IsOpen (D.compSet (i q) k ∩ (S (D.diag k)).position ⁻¹' D.atlas.U (i q)) := by
    obtain ⟨_,_,he⟩ := D.eventually_embedded_compSet (i q)
    exact he.mono fun _ hk ↦ ⟨hk.1,hk.2.1⟩
  refine ⟨i,hi,hsep,?_⟩
  filter_upwards [hcuts, Ioo_mem_nhdsGT (half_pos hρ)] with a ha haρ
  filter_upwards [ha.1, hcov, eventually_all.mpr hpart,
    eventually_all.mpr fun q ↦ D.eventually_sheet_hits (i q) (hi q).2 haρ.1]
    with k hk hcovk hpartk hhits
  refine ⟨hk, fun r hr ↦ ?_⟩
  let K := (S (D.diag k)).position ⁻¹' Metric.closedBall p r
  have hK : K ⊆ (S (D.diag k)).position ⁻¹' Metric.ball p ρ :=
    preimage_mono (Metric.closedBall_subset_ball (by linarith only [hr.1.2,haρ.2]))
  obtain ⟨_,hfinite,_,heq,_⟩ := hr.2.2.1
  refine labels_of_clopen_partition (K := K) (fun q ↦ D.compSet (i q) k) ?_ ?_
    (fun x hx ↦ hcovk.2 x (hK hx)) (heq.trans hn.symm)
  · intro q
    refine ⟨(hpartk q).1.preimage continuous_subtype_val,?_⟩
    have he : ((↑) ⁻¹' D.compSet (i q) k : Set K) = (↑) ⁻¹'
        (D.compSet (i q) k ∩ (S (D.diag k)).position ⁻¹' D.atlas.U (i q)) := by
      ext x
      exact ⟨fun hx ↦ ⟨hx,hU q (Metric.ball_subset_closedBall (hK x.property))⟩,fun hx ↦ hx.1⟩
    rw [he]
    exact (hpartk q).2.preimage continuous_subtype_val
  · intro q
    obtain ⟨x,hx,hxp⟩ := hhits q
    exact ⟨x,hx,Metric.ball_subset_closedBall (Metric.ball_subset_ball hr.1.1.le hxp)⟩

end LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData
