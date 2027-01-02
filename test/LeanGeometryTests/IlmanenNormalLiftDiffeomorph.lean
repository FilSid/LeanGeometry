module

import LeanGeometry.Ilmanen1995.NormalLiftDiffeomorph
import all LeanGeometry.Ilmanen1995.AtlasGenusUnconditionalBound
import Mathlib.Tactic.Linarith
import Mathlib.Util.AssertNoSorry

/-! # The open image of a normal lift on the atlas diagonal -/

open Filter Function Set MeasureTheory Topology TopologicalSpace LeanGeometry.Ilmanen1995
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

-- The local inverse formula holds throughout an open neighborhood in the image.
example {Y M J : Type*} [TopologicalSpace Y] [ChartedSpace Plane Y]
    [TopologicalSpace M] [ChartedSpace Plane M]
    {V : Set Y} (hV : IsOpen V) {Φ : Y → M}
    (hsm : ContMDiffOn IP IP ∞ Φ V) (hinj : InjOn Φ V)
    (hloc : ∀ y ∈ V, ∃ g : OpenPartialHomeomorph Y M,
      y ∈ g.source ∧ g.source ⊆ V ∧ EqOn g Φ g.source)
    (W : J → Set Y) (hW : ∀ j, IsOpen (W j)) (hcov : V ⊆ ⋃ j, W j)
    (R : J → M → Y) (hR : ∀ j, ∀ y ∈ V ∩ W j,
      ContMDiffAt IP IP ∞ (R j) (Φ y) ∧ R j (Φ y) = y) :
    ∃ hI : IsOpen (Φ '' V),
      ∃ e : Diffeomorph IP IP (⟨V, hV⟩ : Opens Y) (⟨Φ '' V, hI⟩ : Opens M) ∞,
        (∀ y, (e y).val = Φ y.val) ∧ (∀ z, Φ (e.symm z).val = z.val) ∧
        ∀ j z, (e.symm z).val ∈ W j → ∀ᶠ w in 𝓝 z, R j w.val = (e.symm w).val := by
  obtain ⟨hI, e, he, he', hleft⟩ :=
    exists_diffeomorph_image_of_local_left_inverse hV hsm hinj hloc W hW hcov R hR
  refine ⟨hI, e, he, he', ?_⟩
  intro j z hz
  have hc := continuous_subtype_val.comp e.symm.continuous
  filter_upwards [((hW j).preimage hc).mem_nhds hz] with w hw
  exact hleft j w hw

variable {M : Type} {E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [T2Space M] [SecondCountableTopology M]
    [IsManifold IP ∞ M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y₀ : E} {T : ℝ}
    {k_seq t_seq : ℕ → ℝ} {Λ : Measure E} {C : ℝ} {b : ℝ → ℝ}

-- Use the actual fixed patches and the closed-ball bounds from the single-index proof.
example (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hsel : HasGaussianBlowupSelection F μ y₀ T k_seq t_seq S W (ν (-1)) Λ C b)
    {K : Set D.atlas.manifold} (hK : IsCompact K) {m l : ℕ}
    {f : Fin l → OpenPartialHomeomorph D.atlas.manifold E2} {K_in : Fin l → Set E2}
    (p : Fin m → FineLimitPlanePatch D f K_in)
    (hcov : K ⊆ ⋃ j, (p j).W_inner)
    {n : ℕ} (q : Fin n → Fin m) (c : Fin n → D.atlas.manifold)
    (hc : ∀ a, c a ∈ (p (q a)).W_inner)
    (s : ℝ) (hs : ∀ a, s ∈ Ioc (0 : ℝ) (p (q a)).ρ₀) :
    ∀ δ > (0 : ℝ), ∀ᶠ k in atTop,
      let X := S (D.diag k)
      ∀ (V : Set D.atlas.manifold) (hV : IsOpen V), V ⊆ K →
      ∀ R : Fin n → ℝ, (∀ a, R a ∈ Ioo ((19 / 60 : ℝ) * s) ((19 / 40 : ℝ) * s)) →
      let B := fun a ↦ (p (q a)).e_φ₀.source ∩ (p (q a)).e_φ₀ ⁻¹'
        Metric.ball ((p (q a)).P₀.orthogonalProjectionOnto (D.atlas.immersion (c a)))
          ((4 / 5 : ℝ) * R a)
      V ⊆ ⋃ a, B a →
      ∀ (L : Fin n → D.atlas.manifold → M) (G : Fin n → Set D.atlas.manifold),
        (∀ a, V ∩ B a ⊆ G a) →
        (∀ a b, ∀ y ∈ V ∩ B a ∩ B b, L a y = L b y) →
        (∀ a, ∀ y ∈ G a, ∃ g : OpenPartialHomeomorph D.atlas.manifold M,
          y ∈ g.source ∧ g.source ⊆ G a ∧
          EqOn g (L a) g.source ∧ ContMDiffOn IP IP ∞ g g.source) →
        (∀ a, ∀ y ∈ G a, L a y ∈ D.compSet (p (q a)).i₀ k ∧
          (p (q a)).r_ret (X.position (L a y)) = y ∧
          X.position (L a y) ∈ Metric.closedBall (D.atlas.immersion (c a)) (3 * s)) →
      ∃ Φ : D.atlas.manifold → M, ∃ hI : IsOpen (Φ '' V),
        ∃ e : Diffeomorph IP IP (⟨V, hV⟩ : Opens D.atlas.manifold) (⟨Φ '' V, hI⟩ : Opens M) ∞,
          (∀ a y, y.val ∈ B a → (e y).val = L a y.val) ∧
          (∀ y, dist (X.position (e y).val) (D.atlas.immersion y.val) < δ) ∧
          (∀ j z, (e.symm z).val ∈ (p j).W_open → z.val ∈ D.compSet (p j).i₀ k ∧
            (p j).r_ret (X.position z.val) = (e.symm z).val) ∧
          ∀ z, X.position z.val - D.atlas.immersion (e.symm z).val ∈
            TauCeti.normalSubspace IP D.atlas.immersion (e.symm z).val := by
  obtain ⟨ε, k₀, hε, hlift⟩ := D.exists_normal_lift_diffeomorph hK
    (fun j ↦ (p j).W_open) (fun j ↦ (p j).U_ret) (fun j ↦ (p j).hW_open)
    (fun y hy ↦ by
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov hy)
      exact mem_iUnion.mpr ⟨j, (p j).hW_in_cl_sub (subset_closure hj)⟩)
    (fun j ↦ (p j).t_ret) (fun j ↦ (p j).ht_ret_open)
    (fun j ↦ (p j).r_ret) (fun j ↦ (p j).hr_ret_sm)
    (fun j ↦ (p j).hr_ret_left) (fun j ↦ (p j).hr_ret_norm) (fun j ↦ (p j).himg_sub)
    (fun j ↦ (p j).i₀) (fun j ↦ (p j).hW_cl_sub)
  intro δ hδ
  have hclose : ∀ᶠ k in atTop, ∀ a, ∀ x ∈ D.compSet (p (q a)).i₀ k,
      (S (D.diag k)).position x ∈ Metric.closedBall (D.atlas.immersion (c a)) (3 * s) →
      dist (D.atlas.immersion ((p (q a)).r_ret ((S (D.diag k)).position x)))
        ((S (D.diag k)).position x) < min ε δ :=
    eventually_all.mpr fun a ↦
      ((p (q a)).hUnif _ (hc a) _ (hs a)).2.2.2.2.2.2 _ (lt_min hε hδ)
  filter_upwards [eventually_ge_atTop k₀, hclose] with k hk hk'
  intro X V hV hVK R hR B hBcov L G hG hagree hloc hprops
  have hB (a) : IsOpen (B a) :=
    (p (q a)).e_φ₀.continuousOn.isOpen_inter_preimage
      (p (q a)).e_φ₀.open_source Metric.isOpen_ball
  have hBA (a) : V ∩ B a ⊆ (p (q a)).W_open := by
    intro y hy
    exact (p (q a)).hball_in_W _ (hc a)
      ⟨_, Metric.ball_subset_ball (by linarith [(hR a).2, (hs a).1, (hs a).2]) hy.2.2,
        (p (q a)).e_φ₀.left_inv hy.2.1⟩
  have hX : ContMDiff IP 𝓘(ℝ, E) ∞ X.position := (hsel.1.2.2.2.1 (D.diag k)).2.2.2.2.1
  obtain ⟨Φ, heq, _, _, _, hdist, _, hI, e, he, _, hlabel, hnorm⟩ :=
    hlift k hk hX V hV hVK n B q hB hBcov hBA L _ (min_le_left ε δ) hagree (by
      intro a y hy
      obtain ⟨g, hgy, _, heg, hsm⟩ := hloc a y (hG a hy)
      exact ⟨g.restrOpen (V ∩ B a) (hV.inter (hB a)), ⟨hgy, hy⟩, fun _ hw ↦ hw.2,
        fun _ hw ↦ heg hw.1, hsm.mono fun _ hw ↦ hw.1⟩) (by
      intro a y hy
      obtain ⟨hC, hr, hcb⟩ := hprops a y (hG a hy)
      have h := hk' a _ hC hcb
      rw [hr, dist_comm] at h
      have hball := ((p (q a)).hUnif _ (hc a) _ (hs a)).1 hcb
      exact ⟨hC, hr, ((p (q a)).hball_tU hball).1, h⟩)
  refine ⟨Φ, hI, e, ?_, ?_, hlabel, hnorm⟩
  · exact fun a y hy ↦ (he y).trans (heq a ⟨y.property, hy⟩)
  · intro y
    rw [he y]
    exact (hdist y.val y.property).trans_le (min_le_right _ _)

assert_no_sorry LeanGeometry.Ilmanen1995.exists_diffeomorph_image_of_local_left_inverse
assert_no_sorry LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData.exists_normal_lift_diffeomorph
