module

public import LeanGeometry.Ilmanen1995.SelectedAtlas
public import LeanGeometry.Ilmanen1995.AtlasMaterialLabels
import all LeanGeometry.Ilmanen1995.AtlasMaterialLabels
import all LeanGeometry.Ilmanen1995.AtlasMaterialCoverage
import Mathlib.Tactic.Linarith

/-! # Matching the gluing atlas to cuts on the original material surface

The regular atlas was formed over a small model of the material. Push
its finite local partition to the actual material, so that any regular
cut with the matching number of components inherits these exact labels.
-/

namespace LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData

open Filter Function MeasureTheory Metric Set Topology ProperImmersedSurfaceSlice
open scoped ContDiff Manifold

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M]
    [BorelSpace M] [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    {M₀ : Type} [TopologicalSpace M₀] [ChartedSpace (ℝ × ℝ) M₀] [MeasurableSpace M₀]
    [BorelSpace M₀] [T2Space M₀] [SecondCountableTopology M₀] [IsManifold IP ∞ M₀]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    {F : ℝ × M₀ → E} {μ : ℝ → Measure M₀} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k t : ℕ → ℝ} {Λ : Measure E} {Z : Set E} {τ : Z → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C : ℝ} {B : ℝ → ℝ}

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] in
/-- A single family of charts labels the original material components
for every small outer radius, on a tail depending on that radius. -/
public theorem original_fiber_labels (u : Diffeomorph IP IP M₀ M ∞)
    (L : UnconditionalShrinkerAtlasData M₀ E (fun i ↦ (S i).pullback u) W ν θ Q)
    (hdiag : L.diag = id)
    (h : HasIntegralGaussianBlowup m y T ν W Z θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t
      (fun i ↦ (S i).pullback u) W (ν (-1)) Λ C B)
    {p : E} (hp : p ∈ (ν (-1)).support \ Q) {n : ℕ} (hθ : θ p = n) :
    ∃ i : ↥(L.atlas.immersion ⁻¹' {p}) → L.atlas.ι,
      (∀ q, q.val ∈ range (L.atlas.ιMap (i q)) ∧ p ∈ L.atlas.D (i q) ∩ L.atlas.U (i q)) ∧
      (Pairwise fun q q' ↦ p ∉ L.atlas.O (i q) (i q')) ∧
      ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ k in atTop,
        ∀ r, (S k).IsCoveringMaterialCut p a r n →
          let K := (S k).position ⁻¹' closedBall p r
          ∃ e : ConnectedComponents K ≃ ↥(L.atlas.immersion ⁻¹' {p}),
            ∀ c, materialComponent c = u '' L.compSet (i (e c)) k ∩ K := by
  obtain ⟨i,hi,hsep,ρ,hρ,hU,hcov⟩ := L.exists_fiber_material_cover h hsel hp
  obtain ⟨hf,hcard⟩ :=
    L.atlas.fiber_multiplicity_eq_density (L.fiber_finite p hp) (L.fiber_mult p hp)
  let := hf.to_subtype
  have hn : Nat.card ↥(L.atlas.immersion ⁻¹' {p}) = n := by exact_mod_cast hcard.trans hθ
  have hpart (q) : ∀ᶠ k in atTop, IsClosed (L.compSet (i q) k) ∧
      IsOpen (L.compSet (i q) k ∩ ((S k).pullback u).position ⁻¹' L.atlas.U (i q)) := by
    obtain ⟨_,_,he⟩ := L.eventually_embedded_compSet (i q)
    rw [hdiag] at he
    exact he.mono fun _ hk ↦ ⟨hk.1,hk.2.1⟩
  rw [hdiag] at hcov
  refine ⟨i,hi,hsep,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos hρ)] with a ha
  have hhits (q) := L.eventually_sheet_hits (i q) (hi q).2 ha.1
  simp only [hdiag,id_eq] at hhits
  filter_upwards [hcov, eventually_all.mpr hpart, eventually_all.mpr hhits]
    with k hcovk hpartk hhitsk
  intro r hr K
  have hK : K ⊆ (S k).position ⁻¹' ball p ρ :=
    preimage_mono (closedBall_subset_ball (by linarith only [hr.1.2,ha.2]))
  obtain ⟨_,hfinite,_,heq,_⟩ := hr.2.2.1
  suffices ∃ e : ConnectedComponents K ≃ ↥(L.atlas.immersion ⁻¹' {p}),
      (∀ c q, materialComponent c ⊆ u '' L.compSet (i q) k ↔ e c = q) ∧
      ∀ c, materialComponent c = u '' L.compSet (i (e c)) k ∩ K by
    exact this.imp fun _ he ↦ he.2
  refine labels_of_clopen_partition (K := K) (fun q ↦ u '' L.compSet (i q) k)
    ?_ ?_ ?_ (heq.trans hn.symm)
  · intro q
    refine ⟨(u.toHomeomorph.isClosedMap _ (hpartk q).1).preimage continuous_subtype_val,?_⟩
    have he : ((↑) ⁻¹' (u '' L.compSet (i q) k) : Set K) = (↑) ⁻¹'
        (u '' (L.compSet (i q) k ∩ ((S k).pullback u).position ⁻¹' L.atlas.U (i q))) := by
      ext x
      constructor
      · rintro ⟨y,hy,hyx⟩
        refine ⟨y,⟨hy,?_⟩,hyx⟩
        change (S k).position (u y) ∈ L.atlas.U (i q)
        rw [hyx]
        exact hU q (ball_subset_closedBall (hK x.property))
      rintro ⟨y,hy,hyx⟩
      exact ⟨y,hy.1,hyx⟩
    rw [he]
    exact (u.toHomeomorph.isOpenMap _ (hpartk q).2).preimage continuous_subtype_val
  · intro q
    obtain ⟨x,hx,hxp⟩ := hhitsk q
    exact ⟨u x,⟨x,hx,rfl⟩,ball_subset_closedBall (ball_subset_ball hr.1.1.le hxp)⟩
  · intro x hx
    obtain ⟨z,rfl⟩ := u.surjective x
    obtain ⟨q,hq,huniq⟩ := hcovk.2 z (hK hx)
    refine ⟨q,⟨z,hq,rfl⟩,?_⟩
    rintro l ⟨w,hw,hwz⟩
    exact huniq l (u.injective hwz ▸ hw)

end LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData
