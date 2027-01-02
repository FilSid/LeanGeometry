module

public import LeanGeometry.Ilmanen1995.AtlasFilledComparison
public import LeanGeometry.Ilmanen1995.PrescribedMaterialDisks
import LeanGeometry.Ilmanen1995.EmbeddedStarDisks
import LeanGeometry.Ilmanen1995.MergedMaterialDiameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # One projection on the material cut and its whole replacement disks

Ilmanen (1995), pp. 24–25. Work on a slightly larger compact window. Choose
the local formulas and the disk budgets before taking the late slice. Combine
the two finite families of obstacles before choosing boundary levels. This
allows every disk meeting the cut to be taken in full, through the same
projection homotopy that gives the nearest-point formulas.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped Classical ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

section Material

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {K : Set A.manifold} {X : M → E}
    {C O : Set E} {U : Opens M} {V : Opens A.manifold} {κ : ℝ}

/-- Record the very same slide on the labelled patches, the original disks
and their disjoint enlargements. In the last family every disk lies over
the open cut and its raw image is a whole embedded disk. -/
@[expose] public def HasWholeProjectionOn (S : A.ProjectionStarCover K) (X : M → E)
    (C O : Set E) (g : Diffeomorph IP IP V U ∞) (hB : X ⁻¹' C ⊆ U)
    (π : unitInterval × (X ⁻¹' C) → A.manifold) (κ : ℝ) : Prop :=
  (∃ (ι : Type) (t : Finset ι) (c : ι → E) (s : ι → ℝ) (T : ι → Opens A.manifold),
    (∀ z ∈ C \ O, ∀ i ∈ t, z ∉ closedBall (c i) (s i)) ∧
    IsMaterialProjectionOn A X g (X ⁻¹' C) hB t c s T π) ∧
  HasWholeMaterialDisks A X C O g.symm hB π κ ∧
  ∃ H, HasMaterialProjectionStars S X g H ∧
    ∀ t x, π (t, x) = H (t, g.symm ⟨x.val, hB x.property⟩)

public theorem HasWholeProjectionOn.mono {S : A.ProjectionStarCover K}
    {g : Diffeomorph IP IP V U ∞} {hB : X ⁻¹' C ⊆ U}
    {π : unitInterval × (X ⁻¹' C) → A.manifold} {η : ℝ}
    (h : HasWholeProjectionOn S X C O g hB π κ) (hle : κ ≤ η) :
    HasWholeProjectionOn S X C O g hB π η :=
  ⟨h.1, h.2.1.mono hle, h.2.2⟩

/-- Forget the chosen labels and the assignments of the smaller disks. -/
public theorem HasLabeledWholeProjectionOn.whole {S : A.ProjectionStarCover K}
    {g : Diffeomorph IP IP V U ∞} {hB : X ⁻¹' C ⊆ U}
    {π : unitInterval × (X ⁻¹' C) → A.manifold}
    {J : Type} {W : J → Set A.manifold} {L : J → Set M}
    (h : HasLabeledWholeProjectionOn S X C O g hB π κ W L) :
    HasWholeProjectionOn S X C O g hB π κ := by
  obtain ⟨ι, _, T, β, hβ, D, P, hc⟩ := h
  obtain ⟨c, s, _, _, ha, hp⟩ := hc.charts
  exact ⟨⟨ι, Finset.univ, c, s, T, ha, hp⟩,
    ⟨hp.2.2.2.2.1, β, hβ, D, P, hc.disks⟩, hc.stars⟩

end Material

namespace UnconditionalShrinkerAtlasData

open ProperImmersedSurfaceSlice

variable {M : Type} {E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T : ℝ}
    {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {θ : E → ℝ} {C L : ℝ} {B : ℝ → ℝ} {Q : Set E} {ε : ℝ}
    {m : ℝ → Measure E} {A : Set E} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d : ℝ}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace Plane M']

/-- Simultaneous control of both families of obstacles with a single threshold.
After selecting the regular levels one may transport the comparison back
to the original material surface and take any admissible cut in the window. Keep the full
open cover of labels fixed before the two final tolerances. Prescribed
connected sets need only be small in total material image diameter. -/
public theorem eventually_exists_prescribed_whole_comparison
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ) :
    ∃ (K₃ : Set D.atlas.manifold) (S₀ : D.atlas.ProjectionStarCover K₃), IsCompact K₃ ∧
      ∀ {ρ : ℝ}, ρ ∈ Ioc (0 : ℝ) (1 / 2) →
    ∃ (n : ℕ) (W₀ : Fin n → Set D.atlas.manifold) (label : Fin n → D.atlas.ι),
      (∀ i, IsOpen (W₀ i)) ∧ K₃ ⊆ ⋃ i, W₀ i ∧
      (∀ i, W₀ i ⊆ range (D.atlas.ιMap (label i))) ∧
      ∀ {ζ η : ℝ}, 0 < ζ → 0 < η →
    ∃ δ > 0, ∀ᶠ j in atTop,
      let X := S (D.diag j)
      let G := D.atlas.immersion
      ∃ (V : Opens D.atlas.manifold) (U : Opens M) (g : Diffeomorph IP IP V U ∞),
        G ⁻¹' K ⊆ V ∧ X.position ⁻¹' K ⊆ U ∧ ∃ F : D.atlas.manifold → E,
        (∀ y : V, F y.val = X.position (g y).val) ∧ ContMDiffOn IP 𝓘(ℝ, E) ∞ F V ∧
        (∀ y ∈ V, dist (F y) (G y) < ζ) ∧
        ∀ {γ : Type} [Fintype γ] (E₀ : γ → Set M),
          (∀ i, IsConnected (E₀ i) ∧ E₀ i ⊆ U ∧ Bornology.IsBounded (X.position '' E₀ i)) →
          (∑ i, Metric.diam (X.position '' E₀ i)) < δ →
        ∃ (ι : Type) (t : Finset ι) (c : ι → E) (s : ι → ℝ),
          (∀ i ∈ t, 0 ≤ s i) ∧ (∑ i ∈ t, 2 * s i) < η ∧
          (∀ γ : ℝ → D.atlas.manifold, ∀ u, ContMDiffAt IR IP ∞ γ u → γ u ∈ V →
            (∀ i ∈ t, F (γ u) ∉ closedBall (c i) (s i)) →
            ‖deriv (F ∘ γ) u - deriv (G ∘ γ) u‖ ≤ 2 * ρ * ‖deriv (G ∘ γ) u‖) ∧
          ∀ {U' : Opens M'} {Y : M' → E} (g' : Diffeomorph IP IP V U' ∞),
            (∀ y : V, F y.val = Y (g' y).val) → ∀ {C O : Set E},
            IsClosed C → IsOpen O → O ⊆ C → C ⊆ K → ∀ hB : Y ⁻¹' C ⊆ U',
            (∀ z ∈ C \ O, ∀ i ∈ t, z ∉ closedBall (c i) (s i)) →
            ∀ (L₀ : Fin n → Set M'), (∀ i, ∀ y : V,
              (g y).val ∈ D.compSet (label i) j → (g' y).val ∈ L₀ i) →
            ∀ (E₁ : γ → Set M'), (∀ i, E₁ i ⊆ U' ∧
              ∀ y : V, (g' y).val ∈ E₁ i → (g y).val ∈ E₀ i) →
            ∃ π, HasPrescribedWholeProjectionOn S₀ Y C O g' hB π η W₀ L₀ E₁ := by
  obtain ⟨r, hr, hsafe⟩ := hK.exists_cthickening_subset_open hQ.2.2.2.1.isOpen_compl hKQ
  obtain ⟨K₃, S₀, J, hK₃, _, ⟨q, hq, _, _⟩, hcmp⟩ := D.eventually_exists_controlled_disk_comparison
    h hsel hQ hd hε hnested hK.cthickening hsafe
  obtain ⟨a, ha, hemb⟩ := S₀.exists_merged_embedding_radius (M := M) hK₃
  refine ⟨K₃, S₀, hK₃, ?_⟩
  intro ρ hρ
  obtain ⟨n, W₀, label, ho, hc, hl, hcmp'⟩ := hcmp hρ
  refine ⟨n, W₀, label, ho, hc, hl, ?_⟩
  intro ζ η hζ hη
  let ξ := min (min (r / 2) (η / 10)) a
  have hξ : 0 < ξ := lt_min (lt_min (half_pos hr) (by positivity)) ha
  have h₁ : ξ ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : ξ ≤ η / 10 := (min_le_left _ _).trans (min_le_right _ _)
  have hξr : 2 * ξ ≤ r := by linarith only [h₁]
  have hξη : 10 * ξ ≤ η := by linarith only [h₂]
  obtain ⟨δ, hδ, hmerge⟩ := q.exists_prescribed_merge_tolerance (M := M) hK₃ hξ
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hcmp' (lt_min (lt_min hζ hξ) (half_pos q.pos)) (lt_min hξ hδ)] with j hj
  obtain ⟨V, U, g, hVK, hV, hU, F, he, hsm, hclose, ι, _, c, s, hs, ht, hsum,
    T, b, H, hdisj, hT, hball, _, hp, hstar, hext, hvel⟩ := hj
  have hKK : K ⊆ cthickening r K := self_subset_cthickening _
  have hd (y) (hy : y ∈ V) := (lt_min_iff.mp (lt_min_iff.mp (hclose y hy)).1)
  refine ⟨V, U, g, (preimage_mono hKK).trans hV, (preimage_mono hKK).trans hU, F, he, hsm,
    fun y hy ↦ (hd y hy).1, ?_⟩
  intro γ _ E₀ hE₀ hdiam
  have hεs := (lt_min_iff.mp ht).1
  have hJsum : (∑ i, J * s i) < δ := by
    have h₁ : 0 ≤ ∑ i, 2 * s i := Finset.sum_nonneg fun i _ ↦ mul_nonneg zero_le_two (hs i).le
    have h₂ := (lt_min_iff.mp hsum).2
    have eqsum : (∑ i, 2 * (J * s i)) = 2 * ∑ i, J * s i := (Finset.mul_sum ..).symm
    rw [eqsum] at h₂
    linarith only [h₁, h₂, hδ]
  have hzero (x : V) : H (0, x) = q.P x.val ((S (D.diag j)).position (g x).val) := by
    rw [← hq]
    exact hstar.zero x
  have hsmall' (x : V) : dist ((S (D.diag j)).position (g x).val)
      (D.atlas.immersion x.val) < q.radius / 2 := by
    rw [← he]
    exact (lt_min_iff.mp (hclose _ x.property)).2
  obtain ⟨α, _, P, d, τ, hm, hin⟩ := hmerge g hVK hsmall' hJsum hp hzero E₀ hE₀ hdiam
  obtain ⟨w, R, hR, htot, hcov⟩ := hm.material_balls hρ hsm hs hball hvel
  have hsmall : (∑ j, 2 * R j) < η := by linarith only [htot, hεs, hξη, hξ]
  have hbuf : D.atlas.immersion ⁻¹' thickening (2 * ξ) K ⊆ V :=
    (preimage_mono ((thickening_mono hξr K).trans (thickening_subset_cthickening _ _))).trans hV
  refine ⟨ι ⊕ α, Finset.univ, Sum.elim c w,
    Sum.elim s R, ?_, ?_, ?_, ?_⟩
  · rintro (i | i) _
    · exact (hs i).le
    · exact (hR i).le
  · rw [Fintype.sum_sum_type]
    change (∑ i, 2 * s i) + (∑ i, 2 * R i) < η
    linarith only [hεs, htot, hξη, hξ]
  · intro γ u hu hmem havo
    exact hvel γ u hu hmem fun i hi ↦
      havo (.inl i) (Finset.mem_univ _) (ball_subset_closedBall (hball i _ hi))
  intro U' Y g' he' C O hC hO hOC hCK hB havo L₀ hlabel E₁ hE₁
  have hstars : HasMaterialProjectionStars S₀ Y g' H := by
    refine ⟨hVK, fun y ↦ ?_, fun y ↦ ?_⟩
    · rw [← he', he]
      exact hstar.close y
    · rw [← he', he]
      exact hstar.zero y
  obtain ⟨β, hβ, D', P', hactive, hsub, hdisk⟩ :=
    (hm.mono (show ξ ≤ η by linarith only [hξη, hξ])).exists_active_material_disks hp g' he'
      hB hC hO hOC (fun i hi ↦ by
        obtain ⟨y, hy, hyv, hyC⟩ := hi
        exact hm.subset_of_meets hbuf (fun x hx ↦ (hd x hx).2)
          i ⟨y, hy, hyv, hCK hyC⟩) (t := Finset.univ) (c := w)
      (fun z hz i _ ↦ havo z hz (.inr i) (Finset.mem_univ _))
      (fun i hi x hx ↦ ⟨Finset.mem_univ _, hcov i hi x hx⟩) (fun i ↦ (hR i).le) hsmall
      (fun i hi ↦ by
        obtain ⟨_, _, _, hem, _⟩ := hemb (min_le_right ..) hstar hp hm i hi
        exact hem)
  have hpres (i) (hi : (E₁ i ∩ Y ⁻¹' C).Nonempty) : ∃ k, E₁ i ⊆ D' k := by
    obtain ⟨l, hl⟩ := hin i
    have hsub' : E₁ i ⊆ materialDiskOpen g' (P l) := by
      intro x hx
      let z : U' := ⟨x, (hE₁ i).1 hx⟩
      apply (mem_materialDiskOpen_iff g' _ z).mpr
      apply hl
      apply (hE₁ i).2
      rwa [g'.apply_symm_apply]
    obtain ⟨k, hk, _⟩ := hactive l (hi.mono (inter_subset_inter_left _ hsub'))
    exact ⟨k, hk.symm ▸ hsub'⟩
  · refine ⟨_, ι, inferInstance, T, β, hβ, D', P',
      ⟨⟨c, s, hs, hεs.trans_le (by linarith only [hξη, hξ]),
        fun z hz i _ ↦ havo z hz (.inl i) (Finset.mem_univ _),
        hp.isMaterialProjectionOn g' he' hdisj (fun i ↦ (hT i).2)
          (fun i y hy ↦ ⟨Finset.mem_univ i, hball i y hy⟩) hB⟩,
      hsub, hdisk, ?_, H, hstars, fun _ _ ↦ rfl⟩, hpres⟩
    intro y hy
    filter_upwards [hext y hy] with z hz
    refine ⟨fun u hu ↦ hlabel u z (hz.1 u hu), ?_⟩
    rw [← he', he]
    exact hz.2

/-- Simultaneous control of both families of obstacles with a single threshold.
After selecting the regular levels one may transport the comparison back
to the original material surface and take any admissible cut in the window. Keep the full
open cover of labels fixed before the two final tolerances. -/
public theorem eventually_exists_labeled_whole_comparison
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ) :
    ∃ (K₃ : Set D.atlas.manifold) (S₀ : D.atlas.ProjectionStarCover K₃), IsCompact K₃ ∧
      ∀ {ρ : ℝ}, ρ ∈ Ioc (0 : ℝ) (1 / 2) →
    ∃ (n : ℕ) (W₀ : Fin n → Set D.atlas.manifold) (label : Fin n → D.atlas.ι),
      (∀ i, IsOpen (W₀ i)) ∧ K₃ ⊆ ⋃ i, W₀ i ∧
      (∀ i, W₀ i ⊆ range (D.atlas.ιMap (label i))) ∧
      ∀ {ζ η : ℝ}, 0 < ζ → 0 < η →
    ∀ᶠ j in atTop,
      let X := S (D.diag j)
      let G := D.atlas.immersion
      ∃ (V : Opens D.atlas.manifold) (U : Opens M) (g : Diffeomorph IP IP V U ∞),
        G ⁻¹' K ⊆ V ∧ X.position ⁻¹' K ⊆ U ∧ ∃ F : D.atlas.manifold → E,
        (∀ y : V, F y.val = X.position (g y).val) ∧ ContMDiffOn IP 𝓘(ℝ, E) ∞ F V ∧
        (∀ y ∈ V, dist (F y) (G y) < ζ) ∧
        ∃ (ι : Type) (t : Finset ι) (c : ι → E) (s : ι → ℝ),
          (∀ i ∈ t, 0 ≤ s i) ∧ (∑ i ∈ t, 2 * s i) < η ∧
          (∀ γ : ℝ → D.atlas.manifold, ∀ u, ContMDiffAt IR IP ∞ γ u → γ u ∈ V →
            (∀ i ∈ t, F (γ u) ∉ closedBall (c i) (s i)) →
            ‖deriv (F ∘ γ) u - deriv (G ∘ γ) u‖ ≤ 2 * ρ * ‖deriv (G ∘ γ) u‖) ∧
          ∀ {U' : Opens M'} {Y : M' → E} (g' : Diffeomorph IP IP V U' ∞),
            (∀ y : V, F y.val = Y (g' y).val) → ∀ {C O : Set E},
            IsClosed C → IsOpen O → O ⊆ C → C ⊆ K → ∀ hB : Y ⁻¹' C ⊆ U',
            (∀ z ∈ C \ O, ∀ i ∈ t, z ∉ closedBall (c i) (s i)) →
            ∀ (L₀ : Fin n → Set M'), (∀ i, ∀ y : V,
              (g y).val ∈ D.compSet (label i) j → (g' y).val ∈ L₀ i) →
            ∃ π, HasLabeledWholeProjectionOn S₀ Y C O g' hB π η W₀ L₀ := by
  obtain ⟨K₃, S₀, hK₃, hh⟩ := D.eventually_exists_prescribed_whole_comparison (M' := M')
    h hsel hQ hd hε hnested hK hKQ
  refine ⟨K₃, S₀, hK₃, ?_⟩
  intro ρ hρ
  obtain ⟨n, W₀, lab, ho, hc, hl, hh'⟩ := hh hρ
  refine ⟨n, W₀, lab, ho, hc, hl, ?_⟩
  intro ζ η hζ hη
  obtain ⟨δ, hδ, hcmp⟩ := hh' hζ hη
  filter_upwards [hcmp] with j hj
  obtain ⟨V, U, g, hV, hU, F, heq, hsm, hclose, hp⟩ := hj
  obtain ⟨ι, t, c, s, hs, hsum, hvel, hproj⟩ :=
    hp (fun _ : Empty ↦ ∅) (fun i ↦ nomatch i) (by simpa using hδ)
  refine ⟨V, U, g, hV, hU, F, heq, hsm, hclose, ι, t, c, s, hs, hsum, hvel, ?_⟩
  intro U' Y g' he' C O hC hO hOC hCK hB havo L₀ hlabel
  obtain ⟨π, hπ⟩ := hproj g' he' hC hO hOC hCK hB havo L₀ hlabel
    (fun _ ↦ ∅) (fun i ↦ nomatch i)
  exact ⟨π, hπ.labeled⟩

/-- Simultaneous control of both families of obstacles with a single threshold.
After selecting the regular levels one may transport the comparison back
to the original material surface and take any admissible cut in the window. -/
public theorem eventually_exists_whole_projection_comparison
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ) :
    ∃ (K₃ : Set D.atlas.manifold) (S₀ : D.atlas.ProjectionStarCover K₃), IsCompact K₃ ∧
      ∀ {ρ ζ η : ℝ}, ρ ∈ Ioc (0 : ℝ) (1 / 2) → 0 < ζ → 0 < η →
    ∀ᶠ j in atTop,
      let X := S (D.diag j)
      let G := D.atlas.immersion
      ∃ (V : Opens D.atlas.manifold) (U : Opens M) (g : Diffeomorph IP IP V U ∞),
        G ⁻¹' K ⊆ V ∧ X.position ⁻¹' K ⊆ U ∧ ∃ F : D.atlas.manifold → E,
        (∀ y : V, F y.val = X.position (g y).val) ∧ ContMDiffOn IP 𝓘(ℝ, E) ∞ F V ∧
        (∀ y ∈ V, dist (F y) (G y) < ζ) ∧
        ∃ (ι : Type) (t : Finset ι) (c : ι → E) (s : ι → ℝ),
          (∀ i ∈ t, 0 ≤ s i) ∧ (∑ i ∈ t, 2 * s i) < η ∧
          (∀ γ : ℝ → D.atlas.manifold, ∀ u, ContMDiffAt IR IP ∞ γ u → γ u ∈ V →
            (∀ i ∈ t, F (γ u) ∉ closedBall (c i) (s i)) →
            ‖deriv (F ∘ γ) u - deriv (G ∘ γ) u‖ ≤ 2 * ρ * ‖deriv (G ∘ γ) u‖) ∧
          ∀ {U' : Opens M'} {Y : M' → E} (g' : Diffeomorph IP IP V U' ∞),
            (∀ y : V, F y.val = Y (g' y).val) → ∀ {C O : Set E},
            IsClosed C → IsOpen O → O ⊆ C → C ⊆ K → ∀ hB : Y ⁻¹' C ⊆ U',
            (∀ z ∈ C \ O, ∀ i ∈ t, z ∉ closedBall (c i) (s i)) →
            ∃ π, HasWholeProjectionOn S₀ Y C O g' hB π η := by
  obtain ⟨K₃, S₀, hK₃, hh⟩ := D.eventually_exists_labeled_whole_comparison (M' := M')
    h hsel hQ hd hε hnested hK hKQ
  refine ⟨K₃, S₀, hK₃, ?_⟩
  intro ρ ζ η hρ hζ hη
  obtain ⟨_, _, _, _, _, _, hcmp⟩ := hh hρ
  filter_upwards [hcmp hζ hη] with j hj
  obtain ⟨V, U, g, hV, hU, F, heq, hsm, hclose, ι, t, c, s, hs, hsum, hvel, hproj⟩ := hj
  refine ⟨V, U, g, hV, hU, F, heq, hsm, hclose, ι, t, c, s, hs, hsum, hvel, ?_⟩
  intro U' Y g' he' C O hC hO hOC hCK hB havo
  obtain ⟨π, hπ⟩ := hproj g' he' hC hO hOC hCK hB havo (fun _ ↦ univ) (fun _ _ _ ↦ trivial)
  exact ⟨π, hπ.whole⟩

end UnconditionalShrinkerAtlasData

end LeanGeometry.Ilmanen1995
