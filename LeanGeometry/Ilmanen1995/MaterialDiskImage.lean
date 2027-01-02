module

public import LeanGeometry.Ilmanen1995.ProjectedDiskImage
public import LeanGeometry.Ilmanen1995.MaterialProjection

/-! # Material images of disks under the raw projection

Use the homotopy at the call in
`MaterialProjection.lean` *before* forgetting that every normal label is fixed.
The coordinates and the two radii are those of `exists_active_chart_disks`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Metric Set Topology
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- For the embedded label map `f` of the material cut, a failure of the literal
raw image statement forces short normal chords from the core to *every* collar
circle, and rules out even a continuous injective replacement relative to this
collar. No injectivity of the ambient immersion or the raw map is used. -/
public theorem EmbeddedShrinkerChartAtlas.exists_disk_projection_alternative
    (A : EmbeddedShrinkerChartAtlas E) {K : Set A.manifold} (hK : IsCompact K) :
    ∃ ε > 0, ∀ {X : Type*} [TopologicalSpace X] (f : X → A.manifold) (F : X → E),
      IsEmbedding f → Continuous F →
      (∀ x, f x ∈ K) → (∀ x, dist (F x) (A.immersion (f x)) < ε) →
      ∃ H : unitInterval × X → A.manifold, Continuous H ∧
        (∀ x, H (1, x) = f x) ∧
        (∀ x, F x - A.immersion (f x) ∈ TauCeti.normalSubspace IP A.immersion (f x) →
          ∀ t, H (t, x) = f x) ∧
        (∀ x, ∃ (U : Set A.manifold) (p : E → A.manifold),
          IsOpen U ∧ f x ∈ U ∧ ContMDiffAt 𝓘(ℝ, E) IP ∞ p (F x) ∧
          ∀ᶠ y in 𝓝 x, H (0, y) = p (F y) ∧ H (0, y) ∈ U ∧
            F y - A.immersion (H (0, y)) ∈ TauCeti.normalSubspace IP A.immersion (H (0, y)) ∧
            ∀ w ∈ U, w ≠ H (0, y) →
              dist (F y) (A.immersion (H (0, y))) < dist (F y) (A.immersion w)) ∧
        ∀ e : OpenPartialHomeomorph A.manifold ℂ, e.target = ball 0 (9 / 4) →
          e.source ⊆ range f →
          let P := f ⁻¹' e.source
          let π := fun x ↦ H (0, x)
          (∀ x ∈ P, 2 < ‖e (f x)‖ →
            F x - A.immersion (f x) ∈ TauCeti.normalSubspace IP A.immersion (f x)) →
          π '' P = e.source ∨
            (∃ x ∈ P, ‖e (f x)‖ ≤ 2 ∧ π x ∉ e.source) ∧
            (∀ b ∈ Ioo (2 : ℝ) (9 / 4), ∃ x ∈ P, ∃ y ∈ P,
              ‖e (f x)‖ ≤ 2 ∧ ‖e (f y)‖ = b ∧ π x = f y ∧ π y = f y ∧
              F x - F y ∈ TauCeti.normalSubspace IP A.immersion (f y) ∧
              dist (F x) (A.immersion (f y)) < dist (F x) (A.immersion (f x))) ∧
            ¬ ∃ q : X → A.manifold, ContinuousOn q P ∧ InjOn q P ∧
              (∀ x ∈ P, 2 < ‖e (f x)‖ → q x = f x) ∧ q '' P = π '' P := by
  obtain ⟨ε, hε, h⟩ := A.exists_uniform_projection_homotopy hK
  refine ⟨ε, hε, ?_⟩
  intro X _ f F hf hF hk hd
  obtain ⟨H, hc, h1, hfix, _, hnear⟩ := h f F hf.continuous hF hk hd
  refine ⟨H, hc, h1, hfix, hnear, ?_⟩
  intro e ht hsub P π hn
  let D := ball (0 : ℂ) (9 / 4)
  have hD : D ⊆ e.target := ht.ge
  obtain ⟨x₀, _⟩ := hsub (e.map_target (hD (mem_ball_self (by norm_num))))
  let : Nonempty X := ⟨x₀⟩
  let m := invFun f ∘ e.symm
  have hm (z) (hz : z ∈ D) : f (m z) = e.symm z :=
    invFun_eq (hsub (e.map_target (hD hz)))
  have hmP : MapsTo m D P := by
    intro z hz
    change f (m z) ∈ e.source
    rw [hm z hz]
    exact e.map_target (hD hz)
  have hme (z) (hz : z ∈ D) : e (f (m z)) = z := by
    rw [hm z hz, e.right_inv (hD hz)]
  have hmim : m '' D = P := by
    apply Subset.antisymm hmP.image_subset
    intro x hx
    have hxD : e (f x) ∈ D := ht.le (e.map_source hx)
    exact ⟨e (f x), hxD, hf.injective ((hm _ hxD).trans (e.left_inv hx))⟩
  have hmc : ContinuousOn m D := hf.continuousOn_iff.mpr
    ((e.continuousOn_symm.mono hD).congr (fun {z} hz ↦ hm z hz))
  have hπ : Continuous π := hc.comp (continuous_const.prodMk continuous_id)
  have hfπ (z) (hz : z ∈ D) (hz' : 2 < ‖z‖) : (π ∘ m) z = e.symm z := by
    exact (hfix _ (hn _ (hmP hz) (by rwa [hme _ hz])) 0).trans (hm _ hz)
  rcases CollaredRegion.projected_disk_image_dichotomy e ht (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num) (hπ.comp_continuousOn hmc) hfπ with him | ⟨⟨z, hz, hesc⟩, hfold, hno⟩
  · left
    rw [← hmim, image_image]
    exact him
  right
  have hcore : closedBall (0 : ℂ) 2 ⊆ D := closedBall_subset_ball (by norm_num)
  refine ⟨⟨m z, hmP (hcore hz), ?_, hesc⟩, ?_, ?_⟩
  · rw [hme _ (hcore hz)]
    simpa using hz
  · intro b hb
    obtain ⟨u, hu, v, hv, he⟩ := hfold b hb
    have hv' : ‖v‖ = b := by simpa using hv
    have hvD : v ∈ D := by unfold D; rw [mem_ball, dist_zero_right, hv']; exact hb.2
    have hu' : ‖u‖ ≤ 2 := by simpa using hu
    have he' : H (0, m u) = f (m v) := he.trans (hm v hvD).symm
    have hvn := hn _ (hmP hvD) (by rw [hme _ hvD, hv']; exact hb.1)
    have hne : f (m u) ≠ f (m v) := by
      intro heq
      have hh := congrArg e heq
      rw [hme _ (hcore hu), hme _ hvD] at hh
      exact hb.1.not_ge (by rwa [hh, hv'] at hu')
    obtain ⟨U, p, _, hU, _, hloc⟩ := hnear (m u)
    obtain ⟨_, _, hnormal, hmin⟩ := hloc.self_of_nhds
    rw [he'] at hnormal hmin
    refine ⟨m u, hmP (hcore hu), m v, hmP hvD, by rwa [hme _ (hcore hu)],
      by rwa [hme _ hvD], he', hfix _ hvn 0, ?_, hmin _ hU hne⟩
    simpa only [sub_sub_sub_cancel_right] using Submodule.sub_mem _ hnormal hvn
  · rintro ⟨q, hq, hi, hqfix, him⟩
    apply hno
    refine ⟨q ∘ m, hq.comp hmc hmP, ?_, ?_, ?_⟩
    · intro u hu v hv heq
      have hh := congrArg (e ∘ f) (hi (hmP hu) (hmP hv) heq)
      rwa [comp_apply, comp_apply, hme _ hu, hme _ hv] at hh
    · intro u hu ha
      exact (hqfix _ (hmP hu) (by rwa [hme _ hu])).trans (hm _ hu)
    · change (q ∘ m) '' D = (π ∘ m) '' D
      rw [← hmim, image_image, image_image] at him
      exact him

open TopologicalSpace

/-- A sufficient geometric test for the literal reading on the material preimage.
It suffices to exclude normal chords from the core to **one** collar circle.
Neither the sign test nor the disk hypotheses refer to the raw projection. The
last diffeomorphism is the actual inverse comparison restricted to the disk,
with target defined using the raw image. -/
public theorem EmbeddedShrinkerChartAtlas.exists_literal_disk_projection_of_separation
    {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    (A : EmbeddedShrinkerChartAtlas E) {K : Set A.manifold} (hK : IsCompact K) :
    ∃ ε > 0, ∀ (V : Opens A.manifold) (U : Opens M) (g : Diffeomorph IP IP V U ∞)
        (X : M → E) (B : Set M) (hB : B ⊆ U), Continuous X →
      let f := fun x : B ↦ (g.symm ⟨x.val, hB x.property⟩).val
      (∀ x, f x ∈ K) → (∀ x, dist (X x.val) (A.immersion (f x)) < ε) →
      ∃ H : unitInterval × B → A.manifold, Continuous H ∧ (∀ x, H (1, x) = f x) ∧
        (∀ x, X x.val - A.immersion (f x) ∈ TauCeti.normalSubspace IP A.immersion (f x) →
          ∀ t, H (t, x) = f x) ∧
        (∀ x, ∃ W : Set A.manifold, IsOpen W ∧ f x ∈ W ∧ H (0, x) ∈ W ∧
          ∀ w ∈ W, w ≠ H (0, x) →
            dist (X x.val) (A.immersion (H (0, x))) < dist (X x.val) (A.immersion w)) ∧
        ∀ e : OpenPartialHomeomorph A.manifold ℂ, e.target = ball 0 (9 / 4) →
          e.source ⊆ range f →
          let P := f ⁻¹' e.source
          let raw := (fun x ↦ H (0, x)) '' P
          (∀ x ∈ P, 2 < ‖e (f x)‖ →
            X x.val - A.immersion (f x) ∈ TauCeti.normalSubspace IP A.immersion (f x)) →
          (∃ b ∈ Ioo (2 : ℝ) (9 / 4), ∀ x ∈ P, ‖e (f x)‖ ≤ 2 →
            ∀ y ∈ P, ‖e (f y)‖ = b →
              X x.val - X y.val ∉ TauCeti.normalSubspace IP A.immersion (f y)) →
          raw = e.source ∧ ∃ (S : Opens U) (T : Opens V) (d : Diffeomorph IP IP S T ∞),
            (∀ x : U, x ∈ S ↔ (g.symm x).val ∈ e.source) ∧
            (∀ y : V, y ∈ T ↔ y.val ∈ raw) ∧ ∀ x : S, (d x).val = g.symm x.val := by
  obtain ⟨ε, hε, h⟩ := A.exists_disk_projection_alternative hK
  refine ⟨ε, hε, ?_⟩
  intro V U g X B hB hX f hk hd
  let i : B → U := fun x ↦ ⟨x.val, hB x.property⟩
  have hi : IsEmbedding i := IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _)
    continuous_subtype_val IsEmbedding.subtypeVal
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp (g.symm.toHomeomorph.isEmbedding.comp hi)
  obtain ⟨H, hc, h1, hfix, hnear, halt⟩ := h f (X ∘ Subtype.val) hf
    (hX.comp continuous_subtype_val) hk hd
  refine ⟨H, hc, h1, hfix, ?_, ?_⟩
  · intro x
    obtain ⟨W, _, ho, hw, _, hloc⟩ := hnear x
    obtain ⟨_, hmem, _, hmin⟩ := hloc.self_of_nhds
    exact ⟨W, ho, hw, hmem, hmin⟩
  intro e ht hfull P raw hn hs
  have heq : raw = e.source := by
    rcases halt e ht hfull hn with hgood | ⟨_, hfold, _⟩
    · exact hgood
    obtain ⟨b, hb, hsep⟩ := hs
    obtain ⟨x, hx, y, hy, hcx, hcy, _, _, hchord, _⟩ := hfold b hb
    exact (hsep x hx hcx y hy hcy hchord).elim
  let S : Opens U := ⟨(fun x : U ↦ (g.symm x).val) ⁻¹' e.source,
    e.open_source.preimage (continuous_subtype_val.comp g.symm.continuous)⟩
  let T : Opens V := ⟨Subtype.val ⁻¹' raw,
    (heq.symm ▸ e.open_source : IsOpen raw).preimage continuous_subtype_val⟩
  have hiff (x : U) : x ∈ S ↔ g.symm x ∈ T := by
    change (g.symm x).val ∈ e.source ↔ (g.symm x).val ∈ raw
    rw [heq]
  refine ⟨heq, S, T, g.symm.subtype hiff, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, ?_⟩
  intro x
  rw [Diffeomorph.subtype_apply_coe]

end LeanGeometry.Ilmanen1995
