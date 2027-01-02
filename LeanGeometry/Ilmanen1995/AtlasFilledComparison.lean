module

public import LeanGeometry.Ilmanen1995.ControlledAtlasLifts
public import LeanGeometry.Ilmanen1995.MaterialProjectionStars
import LeanGeometry.Ilmanen1995.MaterialStars
public import LeanGeometry.Ilmanen1995.AtlasMaterialImage
public import LeanGeometry.Ilmanen1995.CollaredMaterialDiskGluing
import LeanGeometry.Ilmanen1995.ActiveChartDisks
import LeanGeometry.Ilmanen1995.AtlasPrescribedSubdisks
import LeanGeometry.Ilmanen1995.CompactComparisonWindows
import LeanGeometry.Ilmanen1995.FilledMaterialComparison
import LeanGeometry.Ilmanen1995.LargeImageNeighborhood
import LeanGeometry.Ilmanen1995.LiftedDiskFilling
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # A smooth comparison covering both compact preimages

Ilmanen (1995), §4, Theorem 1(iii), pp. 24–25. Work on the diagonal
of the regular atlas. Enlarge the disjoint chart disks, estimate the
lift on their complete collars, fill and glue on the material side,
then recover coverage by the labels. The control of the derivative
allows exceptions only over material balls of small total diameter.
-/

namespace LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open ProperImmersedSurfaceSlice
open scoped Classical ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

private theorem exists_comparison_scales {H δ μ σ ζ η : ℝ}
    (hH : 1 ≤ H) (hδ : 0 < δ) (hμ : 0 < μ) (hσ : 0 < σ) (hζ : 0 < ζ) (hη : 0 < η) :
    ∃ ξ l : ℝ, 0 < ξ ∧ 0 < l ∧ 6 * ξ < δ ∧ ξ < μ ∧ 2 * ξ < σ ∧ 3 * ξ < ζ ∧
      4 * H * l < μ ∧ 41 * H * l < ξ / 2 ∧ 4 * (41 * H) * l < η := by
  have hp := zero_lt_one.trans_le hH
  obtain ⟨ξ, hξ, hu⟩ := exists_between
    (show 0 < min (min (δ / 6) μ) (min (σ / 2) (ζ / 3)) by positivity)
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := (and_congr lt_min_iff lt_min_iff).mp (lt_min_iff.mp hu)
  obtain ⟨l, hl, ht⟩ := exists_between
    (show 0 < min (μ / (4 * H)) (min (ξ / 2 / (41 * H)) (η / (4 * (41 * H)))) by positivity)
  obtain ⟨h₅, h₆, h₇⟩ := (and_congr_right fun _ ↦ lt_min_iff).mp (lt_min_iff.mp ht)
  exact ⟨ξ, l, hξ, hl, by linarith only [h₁], h₂, by linarith only [h₃], by linarith only [h₄],
    by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp h₅,
    by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp h₆,
    by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp h₇⟩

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

/-- One fixed family of local projection formulas works on all sufficiently late
slices for each requested accuracy. The material balls and the balls covering the entire projected deformation
have arbitrarily small *combined* total diameter. The finite open label cover is fixed before
the final tolerances. All applicable labels and the normal lift persist in a
neighborhood of every exterior point, including the seams. -/
public theorem eventually_exists_controlled_disk_comparison
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ) :
    ∃ (K₃ : Set D.atlas.manifold) (C : D.atlas.ProjectionStarCover K₃) (J : ℝ),
      IsCompact K₃ ∧ 0 < J ∧
      (∃ q : ControlledSheetProjection D.atlas K₃, C.project = q.P ∧ C.radius = q.radius ∧
        J = q.L) ∧
      ∀ {ρ : ℝ}, ρ ∈ Ioc (0 : ℝ) (1 / 2) →
    ∃ (n : ℕ) (O : Fin n → Set D.atlas.manifold) (label : Fin n → D.atlas.ι),
      (∀ i, IsOpen (O i)) ∧ K₃ ⊆ ⋃ i, O i ∧
      (∀ i, O i ⊆ range (D.atlas.ιMap (label i))) ∧
      ∀ {ζ η : ℝ}, 0 < ζ → 0 < η →
    ∀ᶠ j in atTop,
      let X := S (D.diag j)
      let G := D.atlas.immersion
      ∃ (V : Opens D.atlas.manifold) (U : Opens M) (g : Diffeomorph IP IP V U ∞),
        (V : Set D.atlas.manifold) ⊆ K₃ ∧ G ⁻¹' K ⊆ V ∧ X.position ⁻¹' K ⊆ U ∧ ∃ F : D.atlas.manifold → E,
        (∀ y : V, F y.val = X.position (g y).val) ∧ ContMDiffOn IP 𝓘(ℝ, E) ∞ F V ∧
        (∀ y ∈ V, dist (F y) (G y) < ζ) ∧
        ∃ (ι : Type) (_ : Fintype ι) (c : ι → E) (s : ι → ℝ),
          (∀ i, 0 < s i) ∧ (∑ i, 2 * s i) < η ∧
          (∑ i, 2 * s i) + (∑ i, 2 * (J * s i)) < η ∧
          ∃ (T : ι → Opens D.atlas.manifold) (b : ι → D.atlas.manifold)
              (H : unitInterval × V → D.atlas.manifold),
            Pairwise (Disjoint on fun i ↦ (T i : Set D.atlas.manifold)) ∧
            (∀ i, T i ≤ V ∧ Nonempty (Diffeomorph IP IP (T i) CollaredRegion.modelDisk ∞)) ∧
            (∀ i, ∀ y ∈ T i, F y ∈ ball (c i) (s i)) ∧
            (∀ y ∈ V, (∀ i, y ∉ T i) → F y - G y ∈ TauCeti.normalSubspace IP G y) ∧
            IsCoveredProjection D.atlas F V T s b J H ∧
            HasMaterialProjectionStars C X.position g H ∧
            (∀ y : V, (∀ i, y.val ∉ T i) → ∀ᶠ z in 𝓝 y,
              (∀ u, z.val ∈ O u → (g z).val ∈ D.compSet (label u) j) ∧
              X.position (g z).val - G z.val ∈ TauCeti.normalSubspace IP G z.val) ∧
            ∀ γ : ℝ → D.atlas.manifold, ∀ u, ContMDiffAt IR IP ∞ γ u → γ u ∈ V →
              (∀ i, γ u ∉ T i) →
              ‖deriv (F ∘ γ) u - deriv (G ∘ γ) u‖ ≤ 2 * ρ * ‖deriv (G ∘ γ) u‖ := by
  obtain ⟨Ω, K', K₀, K₁, K₂, α, hΩ, hKΩ, hcl, hK', hsub, hα, hpad, hK₁, hth, hK₂, hK₂Q⟩ :=
    exists_compact_comparison_windows hK hKQ hQ.2.2.2.1
  have hΩK' : Ω ⊆ K' := subset_closure.trans (hcl.trans interior_subset)
  have hKK : K' ⊆ K₁ := (hsub.trans interior_subset).trans
    ((self_subset_thickening hα _).trans (hpad.trans interior_subset))
  have hK₁Q := (self_subset_thickening hα _).trans (hth.trans hK₂Q)
  have hK'Q := hKK.trans hK₁Q
  obtain ⟨q⟩ := D.atlas.nonempty_controlledSheetProjection (D.isCompact_preimage K₁ hK₁ hK₁Q)
  obtain ⟨Cstar, hPstar, hrstar⟩ := q.exists_projectionStarCover
    (D.isCompact_preimage K₁ hK₁ hK₁Q)
  refine ⟨_, Cstar, q.L, D.isCompact_preimage K₁ hK₁ hK₁Q, q.Lpos,
    ⟨q, hPstar, hrstar, rfl⟩, ?_⟩
  intro ρ hρ
  have hJ := add_pos zero_lt_one q.Lpos
  obtain ⟨V₀, hoV, hV₀, hdom, δ, hδ, hlarge⟩ := D.atlas.exists_largeImageNeighborhood
    (D.isCompact_preimage K' hK' hK'Q) (isOpen_interior.preimage D.atlas.continuous_immersion)
    (preimage_mono hsub)
  obtain ⟨_, O, label, R, H, ho, hc, hl, _, hH, hlift⟩ :=
    D.exists_controlled_atlas_lifts_with_normals hsel hQ hε hK₁ hK₁Q hρ
  refine ⟨_, O, label, ho, hc, hl, ?_⟩
  intro ζ η hζ hη
  obtain ⟨ζ₀, hζ₀, η₀, hη₀, hcover⟩ := D.exists_material_image_cover h hsel hnested hK hΩ hKΩ
    hK' hK'Q hcl O label ho ((preimage_mono (hΩK'.trans hKK)).trans hc) hl
  obtain ⟨σ, hσ, hfill⟩ := D.exists_prescribed_subdisks h hsel hQ hd hε hK₂ hK₂Q
  obtain ⟨ξ, l, hξ, hl, hξδ, hξα, hξσ, hξζ, hlα, hlξ, hlη⟩ :=
    exists_comparison_scales hH hδ hα hσ (lt_min hζ₀ (lt_min hζ q.pos))
      (lt_min hη₀ (lt_min hη (div_pos hη hJ)))
  filter_upwards [hlift (half_pos hξ) hl, hfill, hcover] with j hj hjfill hjcover
  intro X G
  obtain ⟨W, Φ, _, hloc, hinj, hpos, hnormal, hlabel, hvel, m, e, c, r, he, he', hr, hsum,
    hpair, hmiss, hctrl⟩ := hj
  let D₀ := fun i ↦ (e i).symm '' closedBall (c i) (r i)
  let I := {i : Fin m // (D₀ i ∩ V₀).Nonempty}
  obtain ⟨b, T, k, f, hb, hrI, _, hT, _, hmeet, hTK, hTe, hs, ht, hf, _, _, hloc', hi, hann,
    hdiam, _, hcoordW, hannW, _, hBW⟩ := CollaredRegion.exists_active_chart_disks
    D.atlas.continuous_immersion e c r he he' hr hsum hpair hmiss (fun i ↦ (hctrl i).1)
    (fun i ↦ (hctrl i).2.1) hH (hdom.trans (preimage_mono interior_subset)) hpad hlα
  let V : Opens D.atlas.manifold := ⟨V₀ ∪ ⋃ i, (T i : Set D.atlas.manifold),
    hoV.union (isOpen_iUnion fun i ↦ (T i).isOpen)⟩
  have hV : G ⁻¹' K' ⊆ V := hV₀.trans subset_union_left
  have hTV (i : I) : T i ≤ V := fun _ hx ↦ Or.inr (mem_iUnion.mpr ⟨i, hx⟩)
  have hconn (i : I) : IsPreconnected (T i : Set D.atlas.manifold) := by
    rw [hTe]
    exact isPreconnected_ball.image _ ((e i.val).continuousOn_symm.mono
      ((ball_subset_closedBall.trans (closedBall_subset_closedBall
        ((hb i).2.le.trans (min_le_left _ _)))).trans (hctrl i.val).1))
  have hesc := hlarge (fun i ↦ (T i : Set D.atlas.manifold)) hconn hmeet
  let w : ℂ := 17 / 8
  have hw : w ∈ collarAnnulus := by
    have hh : ‖w‖ = 17 / 8 := by norm_num [w, norm_div]
    exact ⟨by rw [hh]; norm_num, by rw [hh]; norm_num⟩
  let x := fun i : I ↦ (f i).symm w
  let p := fun i : I ↦ X.position (Φ (x i))
  let z := fun i : I ↦ G (x i)
  let a := fun i : I ↦ 41 * H * r i.val
  have hH' := zero_lt_one.trans_le hH
  have hrad (i : I) : 0 < a i ∧ a i < ξ / 2 :=
    ⟨mul_pos (by positivity) (hr i.val).1, (mul_lt_mul_of_pos_left
      ((Finset.single_le_sum (fun j _ ↦ (hr j).1.le) (Finset.mem_univ i.val)).trans_lt hsum)
      (by positivity : 0 < 41 * H)).trans hlξ⟩
  have ha (i : I) : a i ∈ Ioo (0 : ℝ) ξ :=
    ⟨(hrad i).1, (hrad i).2.trans (half_lt_self hξ)⟩
  have haσ (i : I) : 2 * a i ≤ σ := by linarith only [hξσ, (ha i).2]
  have htotal : (∑ i, 4 * a i) < min η₀ (min η (η / (1 + q.L))) := by
    simp only [a, ← Finset.mul_sum]
    rw [← mul_assoc]
    exact (mul_lt_mul_of_pos_left hrI (by positivity : 0 < 4 * (41 * H))).trans hlη
  have hx (i : I) : x i ∈ T i := (hann i hw).1
  have hp (i : I) : dist (p i) (z i) < ξ / 2 :=
    hpos _ (hannW i (mem_image_of_mem _ hw))
  have hpK (i : I) : p i ∈ K₂ :=
    hth (mem_thickening_iff.mpr ⟨z i, interior_subset (hTK i (hx i)),
      (hp i).trans ((half_lt_self hξ).trans hξα)⟩)
  have hsmall (i : I) (y) (hy : y ∈ T i) : dist (G y) (z i) ≤ a i := by
    apply (hdiam i _ hy _ (hx i)).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 41) hH'.le) (hr i.val).1.le
  have hTsub (i : I) (y) (hy : y ∈ T i) : dist (G y) (p i) < ξ := by
    apply lt_of_le_of_lt (dist_triangle _ (z i) _)
    rw [dist_comm (z i) (p i)]
    exact (add_lt_add ((hsmall i _ hy).trans_lt (hrad i).2) (hp i)).trans_eq (add_halves ξ)
  have hball (i : I) : MapsTo (Φ ∘ (f i).symm) collarAnnulus
      (X.position ⁻¹' ball (p i) (a i)) := by
    intro u hu
    have hu' := hann i hu
    have hw' := hann i hw
    rw [hTe] at hu' hw'
    apply (dist_le_of_controlled_atlas_lift (X := X.position ∘ Φ) hρ hH (hr i.val).1
      ((hb i).2.trans_le (min_le_left _ _)) hvel (e i.val).symm (hctrl i.val).2.2
      (hcoordW i) hu' hw').trans_lt
    unfold a
    linarith only [mul_lt_mul_of_pos_left ((hb i).2.trans_le (min_le_right _ _)) hH',
      mul_pos hH' (hr i.val).1]
  obtain ⟨U, g, hg, hdisk⟩ := CollaredRegion.exists_glued_lifted_disk_filling
    V T k f hs ht hf hT hTV hloc' hi Φ hloc hinj hBW hannW X.position G
    D.atlas.continuous_immersion p (fun _ ↦ rfl) a ha (half_lt_self hξ) hξδ hpos
    (fun i _ hy ↦ mem_closedBall.mpr (hTsub i _ hy).le) hesc hpK haσ hball hjfill
  have hoff (y : V) (hy : ∀ i, y.val ∉ T i) : y.val ∈ W ∧ (g y).val = Φ y.val := by
    have hext : y.val ∈ (V : Set D.atlas.manifold) \ ⋃ i, (f i).symm '' closedBall 0 2 := by
      refine ⟨y.property, ?_⟩
      intro hm
      obtain ⟨i, hi⟩ := mem_iUnion.mp hm
      apply hy i
      change y.val ∈ (T i : Set D.atlas.manifold)
      rw [← hs]
      have he : closedBall (0 : ℂ) 2 ⊆ (f i).target := by
        rw [ht]
        exact closedBall_subset_ball (by norm_num)
      exact (image_mono he).trans (f i).symm.mapsTo.image_subset hi
    exact ⟨hBW hext, hg y hext⟩
  obtain ⟨hU, F, hF, hsm, hclose, _, hbudget, _⟩ := D.filled_material_comparison
    j O label hjcover (hsel.1.2.2.2.1 (D.diag j)).2.2.2.2.1 V U g hV W Φ
    (fun y hy ↦ (hpos y hy).trans (half_lt_self hξ)) hlabel hvel
    T p z a ha htotal hTsub hsmall hoff hdisk hξ hξζ
  have hVK : (V : Set D.atlas.manifold) ⊆ G ⁻¹' K₁ := by
    intro y hy
    change G y ∈ K₁
    rcases hy with hy | hy
    · exact interior_subset (hpad (self_subset_thickening hα _ (interior_subset (hdom hy))))
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact interior_subset (hTK i hi)
  have hmat (i : I) (y) (hy : y ∈ T i) : F y ∈ ball (p i) (2 * a i) := by
    rw [show F y = _ from hF ⟨y, hTV i hy⟩]
    exact hdisk i ⟨y, hTV i hy⟩ hy
  have hnorm (y) (hy : y ∈ V) (hy' : ∀ i, y ∉ T i) :
      F y - G y ∈ TauCeti.normalSubspace IP G y := by
    obtain ⟨hw, he⟩ := hoff ⟨y, hy⟩ hy'
    rw [show F y = _ from hF ⟨y, hy⟩, he]
    exact hnormal y hw
  have hξq := (lt_min_iff.mp (lt_min_iff.mp hξζ).2).2
  have hH' := q.isCoveredProjection_slide (s := fun i ↦ 2 * a i) hVK hsm.continuousOn
    (fun y hy ↦ (lt_min_iff.mp (hclose y hy)).2) hnorm p hx
    (fun i ↦ by linarith only [(hrad i).2, hξq, hξ]) hTV hconn
    (fun i ↦ hnormal _ (hannW i (mem_image_of_mem _ hw)))
    (fun i y hy ↦ mem_ball.mpr ((hsmall i y hy).trans_lt (by linarith only [(ha i).1])))
    (fun i y hy ↦ (hTsub i y hy).trans (by linarith only [hξq, hξ])) hmat
  let B := ⋃ i, (f i).symm '' closedBall 0 2
  have hcore (i : I) : closedBall (0 : ℂ) 2 ⊆ (f i).target := by
    rw [ht]
    exact closedBall_subset_ball (by norm_num)
  have hclosed : IsClosed B := isClosed_iUnion_of_finite fun i ↦
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((f i).continuousOn_symm.mono (hcore i))).isClosed
  have hoffB (y) (hy : ∀ i, y ∉ T i) : y ∉ B := by
    intro hmem
    obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
    apply hy i
    change y ∈ (T i : Set D.atlas.manifold)
    rw [← hs]
    exact (image_mono (hcore i)).trans (f i).symm.mapsTo.image_subset hi
  refine ⟨V, U, g, hVK, (preimage_mono (hKΩ.trans hΩK')).trans hV, hU, F, hF, hsm,
    fun y hy ↦ (lt_min_iff.mp (hclose y hy)).1, I, inferInstance, p, fun i ↦ 2 * a i,
    fun i ↦ mul_pos zero_lt_two (ha i).1, (lt_min_iff.mp hbudget).1, ?_,
    T, x, _, hT, fun i ↦ ⟨hTV i, ⟨k i⟩⟩, hmat, hnorm, hH',
    q.hasMaterialProjectionStars hPstar hrstar hVK g hF
      (fun y hy ↦ (lt_min_iff.mp (hclose y hy)).2), ?_, ?_⟩
  · have hbgt := (lt_div_iff₀ hJ).mp (lt_min_iff.mp hbudget).2
    apply lt_of_eq_of_lt _ hbgt
    rw [mul_add, mul_one, Finset.sum_mul]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
  · intro y hy
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (hclosed.isOpen_compl.eventually_mem (hoffB y.val hy))] with z hz
    have hext : z.val ∈ (V : Set D.atlas.manifold) \ B := ⟨z.property, hz⟩
    rw [hg z hext]
    exact ⟨fun u hu ↦ hlabel u _ ⟨hBW hext, hu⟩, hnormal _ (hBW hext)⟩
  intro γ u hc hu havo
  have hmiss := hoffB _ havo
  have heq : F ∘ γ =ᶠ[𝓝 u] X.position ∘ Φ ∘ γ := by
    filter_upwards [hc.continuousAt.eventually
      ((V.isOpen.sdiff hclosed).eventually_mem ⟨hu, hmiss⟩)] with v hv
    change F (γ v) = X.position (Φ (γ v))
    rw [show F (γ v) = _ from hF ⟨γ v, hv.1⟩, hg _ hv]
  rw [heq.deriv_eq]
  exact (hvel γ u hc (hBW ⟨hu, hmiss⟩)).2

/-- One fixed family of local projection formulas works on all sufficiently late
slices for each requested accuracy. The material balls and the balls covering the entire projected deformation
have arbitrarily small *combined* total diameter. The finite open label cover is fixed before
the final tolerances. All applicable labels and the normal lift persist in a
neighborhood of every exterior point, including the seams. -/
public theorem eventually_exists_labeled_disk_comparison
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ) :
    ∃ (K₃ : Set D.atlas.manifold) (C : D.atlas.ProjectionStarCover K₃) (J : ℝ),
      IsCompact K₃ ∧ 0 < J ∧
      ∀ {ρ : ℝ}, ρ ∈ Ioc (0 : ℝ) (1 / 2) →
    ∃ (n : ℕ) (O : Fin n → Set D.atlas.manifold) (label : Fin n → D.atlas.ι),
      (∀ i, IsOpen (O i)) ∧ K₃ ⊆ ⋃ i, O i ∧
      (∀ i, O i ⊆ range (D.atlas.ιMap (label i))) ∧
      ∀ {ζ η : ℝ}, 0 < ζ → 0 < η →
    ∀ᶠ j in atTop,
      let X := S (D.diag j)
      let G := D.atlas.immersion
      ∃ (V : Opens D.atlas.manifold) (U : Opens M) (g : Diffeomorph IP IP V U ∞),
        (V : Set D.atlas.manifold) ⊆ K₃ ∧ G ⁻¹' K ⊆ V ∧ X.position ⁻¹' K ⊆ U ∧ ∃ F : D.atlas.manifold → E,
        (∀ y : V, F y.val = X.position (g y).val) ∧ ContMDiffOn IP 𝓘(ℝ, E) ∞ F V ∧
        (∀ y ∈ V, dist (F y) (G y) < ζ) ∧
        ∃ (ι : Type) (_ : Fintype ι) (c : ι → E) (s : ι → ℝ),
          (∀ i, 0 < s i) ∧ (∑ i, 2 * s i) < η ∧
          (∑ i, 2 * s i) + (∑ i, 2 * (J * s i)) < η ∧
          ∃ (T : ι → Opens D.atlas.manifold) (b : ι → D.atlas.manifold)
              (H : unitInterval × V → D.atlas.manifold),
            Pairwise (Disjoint on fun i ↦ (T i : Set D.atlas.manifold)) ∧
            (∀ i, T i ≤ V ∧ Nonempty (Diffeomorph IP IP (T i) CollaredRegion.modelDisk ∞)) ∧
            (∀ i, ∀ y ∈ T i, F y ∈ ball (c i) (s i)) ∧
            (∀ y ∈ V, (∀ i, y ∉ T i) → F y - G y ∈ TauCeti.normalSubspace IP G y) ∧
            IsCoveredProjection D.atlas F V T s b J H ∧
            HasMaterialProjectionStars C X.position g H ∧
            (∀ y : V, (∀ i, y.val ∉ T i) → ∀ᶠ z in 𝓝 y,
              (∀ u, z.val ∈ O u → (g z).val ∈ D.compSet (label u) j) ∧
              X.position (g z).val - G z.val ∈ TauCeti.normalSubspace IP G z.val) ∧
            ∀ γ : ℝ → D.atlas.manifold, ∀ u, ContMDiffAt IR IP ∞ γ u → γ u ∈ V →
              (∀ i, γ u ∉ T i) →
              ‖deriv (F ∘ γ) u - deriv (G ∘ γ) u‖ ≤ 2 * ρ * ‖deriv (G ∘ γ) u‖ := by
  obtain ⟨K₃, C, J, hK₃, hJ, _, hh⟩ := D.eventually_exists_controlled_disk_comparison
    h hsel hQ hd hε hnested hK hKQ
  exact ⟨K₃, C, J, hK₃, hJ, hh⟩

/-- One fixed family of local projection formulas works on all sufficiently late
slices for each requested accuracy. The material balls and the balls covering the entire projected deformation
have arbitrarily small *combined* total diameter. No bound on the count is needed. -/
public theorem eventually_exists_covered_disk_comparison
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ) :
    ∃ (K₃ : Set D.atlas.manifold) (C : D.atlas.ProjectionStarCover K₃) (J : ℝ),
      IsCompact K₃ ∧ 0 < J ∧
      ∀ {ρ ζ η : ℝ}, ρ ∈ Ioc (0 : ℝ) (1 / 2) → 0 < ζ → 0 < η →
    ∀ᶠ j in atTop,
      let X := S (D.diag j)
      let G := D.atlas.immersion
      ∃ (V : Opens D.atlas.manifold) (U : Opens M) (g : Diffeomorph IP IP V U ∞),
        (V : Set D.atlas.manifold) ⊆ K₃ ∧ G ⁻¹' K ⊆ V ∧ X.position ⁻¹' K ⊆ U ∧ ∃ F : D.atlas.manifold → E,
        (∀ y : V, F y.val = X.position (g y).val) ∧ ContMDiffOn IP 𝓘(ℝ, E) ∞ F V ∧
        (∀ y ∈ V, dist (F y) (G y) < ζ) ∧
        ∃ (ι : Type) (_ : Fintype ι) (c : ι → E) (s : ι → ℝ),
          (∀ i, 0 < s i) ∧ (∑ i, 2 * s i) < η ∧
          (∑ i, 2 * s i) + (∑ i, 2 * (J * s i)) < η ∧
          ∃ (T : ι → Opens D.atlas.manifold) (b : ι → D.atlas.manifold)
              (H : unitInterval × V → D.atlas.manifold),
            Pairwise (Disjoint on fun i ↦ (T i : Set D.atlas.manifold)) ∧
            (∀ i, T i ≤ V ∧ Nonempty (Diffeomorph IP IP (T i) CollaredRegion.modelDisk ∞)) ∧
            (∀ i, ∀ y ∈ T i, F y ∈ ball (c i) (s i)) ∧
            (∀ y ∈ V, (∀ i, y ∉ T i) → F y - G y ∈ TauCeti.normalSubspace IP G y) ∧
            IsCoveredProjection D.atlas F V T s b J H ∧
            HasMaterialProjectionStars C X.position g H ∧
            ∀ γ : ℝ → D.atlas.manifold, ∀ u, ContMDiffAt IR IP ∞ γ u → γ u ∈ V →
              (∀ i, γ u ∉ T i) →
              ‖deriv (F ∘ γ) u - deriv (G ∘ γ) u‖ ≤ 2 * ρ * ‖deriv (G ∘ γ) u‖ := by
  obtain ⟨K₃, C, J, hK₃, hJ, hh⟩ := D.eventually_exists_labeled_disk_comparison
    h hsel hQ hd hε hnested hK hKQ
  refine ⟨K₃, C, J, hK₃, hJ, ?_⟩
  intro ρ ζ η hρ hζ hη
  obtain ⟨_, _, _, _, _, _, hcmp⟩ := hh hρ
  filter_upwards [hcmp hζ hη] with j hj
  obtain ⟨V, U, g, hVK, hV, hU, F, he, hsm, hclose, ι, hι, c, s, hs, ht, hsum,
    T, b, H, hdisj, hT, hball, hnorm, hp, hstar, _, hvel⟩ := hj
  exact ⟨V, U, g, hVK, hV, hU, F, he, hsm, hclose, ι, hι, c, s, hs, ht, hsum,
    T, b, H, hdisj, hT, hball, hnorm, hp, hstar, hvel⟩

/-- On each sufficiently late slice retain the actual disjoint disks where
the normal lift was replaced. Their material images lie inside the obstacle
balls of the velocity estimate. Outside the disks the displacement is normal. -/
public theorem eventually_exists_normal_disk_comparison
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ)
    {ρ ζ η : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 2)) (hζ : 0 < ζ) (hη : 0 < η) :
    ∀ᶠ j in atTop,
      let X := S (D.diag j)
      let G := D.atlas.immersion
      ∃ (V : Opens D.atlas.manifold) (U : Opens M) (g : Diffeomorph IP IP V U ∞),
        G ⁻¹' K ⊆ V ∧ X.position ⁻¹' K ⊆ U ∧ ∃ F : D.atlas.manifold → E,
        (∀ y : V, F y.val = X.position (g y).val) ∧ ContMDiffOn IP 𝓘(ℝ, E) ∞ F V ∧
        (∀ y ∈ V, dist (F y) (G y) < ζ) ∧
        ∃ (ι : Type) (t : Finset ι) (c : ι → E) (s : ι → ℝ),
          (∀ i ∈ t, 0 ≤ s i) ∧ (∑ i ∈ t, 2 * s i) < η ∧
          (∃ T : ι → Opens D.atlas.manifold,
            Pairwise (Disjoint on fun i ↦ (T i : Set D.atlas.manifold)) ∧
            (∀ i, T i ≤ V ∧ Nonempty (Diffeomorph IP IP (T i) CollaredRegion.modelDisk ∞)) ∧
            (∀ i, ∀ y ∈ T i, i ∈ t ∧ F y ∈ ball (c i) (s i)) ∧
            ∀ y ∈ V, (∀ i, y ∉ T i) →
              F y - G y ∈ TauCeti.normalSubspace IP G y) ∧
          ∀ γ : ℝ → D.atlas.manifold, ∀ u, ContMDiffAt IR IP ∞ γ u → γ u ∈ V →
            (∀ i ∈ t, F (γ u) ∉ closedBall (c i) (s i)) →
            ‖deriv (F ∘ γ) u - deriv (G ∘ γ) u‖ ≤ 2 * ρ * ‖deriv (G ∘ γ) u‖ := by
  obtain ⟨_, _, _, _, _, h⟩ := D.eventually_exists_covered_disk_comparison
    h hsel hQ hd hε hnested hK hKQ
  filter_upwards [h hρ hζ hη] with j hj
  obtain ⟨V, U, g, _, hV, hU, F, he, hF, hd, ι, _, c, s, hs, ht, _, T, _, _, hp, hT,
    hf, hn, _, _, hv⟩ := hj
  refine ⟨V, U, g, hV, hU, F, he, hF, hd, ι, Finset.univ, c, s, fun i _ ↦ (hs i).le, ht,
    ⟨T, hp, hT, fun i y hy ↦ ⟨Finset.mem_univ i, hf i y hy⟩, hn⟩, ?_⟩
  intro γ u hu hmem havo
  exact hv γ u hu hmem fun i hi ↦ havo i (Finset.mem_univ i) (ball_subset_closedBall (hf i _ hi))

/-- Choose the two open sets and the diffeomorphism on every sufficiently
late slice. Both complete preimages are included. The bad balls refer to
the image of the comparison, so that avoiding them gives regular levels. -/
public theorem eventually_exists_filled_atlas_comparison
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ)
    {ρ ζ η : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 2)) (hζ : 0 < ζ) (hη : 0 < η) :
    ∀ᶠ j in atTop,
      let X := S (D.diag j)
      let G := D.atlas.immersion
      ∃ (V : Opens D.atlas.manifold) (U : Opens M) (g : Diffeomorph IP IP V U ∞),
        G ⁻¹' K ⊆ V ∧ X.position ⁻¹' K ⊆ U ∧ ∃ F : D.atlas.manifold → E,
        (∀ y : V, F y.val = X.position (g y).val) ∧ ContMDiffOn IP 𝓘(ℝ, E) ∞ F V ∧
        (∀ y ∈ V, dist (F y) (G y) < ζ) ∧
        ∃ (ι : Type) (t : Finset ι) (c : ι → E) (s : ι → ℝ),
          (∀ i ∈ t, 0 ≤ s i) ∧ (∑ i ∈ t, 2 * s i) < η ∧
          ∀ γ : ℝ → D.atlas.manifold, ∀ u, ContMDiffAt IR IP ∞ γ u → γ u ∈ V →
            (∀ i ∈ t, F (γ u) ∉ closedBall (c i) (s i)) →
            ‖deriv (F ∘ γ) u - deriv (G ∘ γ) u‖ ≤ 2 * ρ * ‖deriv (G ∘ γ) u‖ := by
  filter_upwards [D.eventually_exists_normal_disk_comparison h hsel hQ hd hε hnested
    hK hKQ hρ hζ hη] with j hj
  intro X G
  obtain ⟨V, U, g, hV, hU, F, hF, hsm, hclose, ι, t, c, s, hs, hsum, _, hvel⟩ := hj
  exact ⟨V, U, g, hV, hU, F, hF, hsm, hclose, ι, t, c, s, hs, hsum, hvel⟩

end LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData
