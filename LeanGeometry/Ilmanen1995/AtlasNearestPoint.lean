module

public import LeanGeometry.Ilmanen1995.AtlasGenusNormalBundleRetraction
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! # Nearest points on a single sheet of the regular shrinker atlas

Ilmanen (1995), p. 24, before (24). Distances are minimized within a sheet.
Distinct sheets of an immersed surface may have the same ambient image.
-/

namespace LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas

open Filter Function Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E)

private theorem normal_of_local_min {x : A.manifold} {z : E}
    (hm : IsLocalMin (fun w ↦ dist z (A.immersion w)) x) :
    z - A.immersion x ∈ TauCeti.normalSubspace IP A.immersion x := by
  let e := extChartAt IP x
  let F := A.immersion ∘ e.symm
  have he : e.symm (e x) = x := e.left_inv (mem_extChartAt_source x)
  have hF : F (e x) = A.immersion x := congrArg A.immersion he
  have hc : IsLocalMin (fun w ↦ dist z (F w)) (e x) := by
    have hm' : IsLocalMin (fun w ↦ dist z (A.immersion w)) (e.symm (e x)) := he.symm ▸ hm
    exact hm'.comp_continuous (continuousAt_extChartAt_symm (I := IP) x)
  have hd : DifferentiableAt ℝ F (e x) := by
    have ha := A.contMDiff_immersion.mdifferentiable (by simp) x
    have h := ha.differentiableWithinAt_writtenInExtChartAt
    rw [writtenInExtChartAt, extChartAt_model_space_eq_id, modelWithCornersSelf_coe,
      range_id, differentiableWithinAt_univ] at h
    exact h
  have hmin : IsLocalMin (fun w ↦ ‖F w - z‖ ^ 2) (e x) := by
    filter_upwards [hc] with w hw
    simp only [← dist_eq_norm, dist_comm _ z]
    exact pow_le_pow_left₀ dist_nonneg hw 2
  have hzero := ((hd.hasFDerivAt.sub_const z).norm_sq).fderiv.symm.trans hmin.fderiv_eq_zero
  rw [TauCeti.normalSubspace_eq_of_mem_source (mem_extChartAt_source x) hd,
    Submodule.mem_orthogonal']
  rintro _ ⟨v, rfl⟩
  have hval := DFunLike.congr_fun hzero v
  change (2 : ℕ) • ⟪F (e x) - z, fderiv ℝ F (e x) v⟫_ℝ = 0 at hval
  rw [hF, two_smul] at hval
  change ⟪z - A.immersion x, fderiv ℝ F (e x) v⟫_ℝ = 0
  rw [← neg_sub, inner_neg_left]
  linarith

private theorem eq_of_normal_displacements {W : Set A.manifold} {δ : ℝ}
    (hi : InjOn (fun q : A.manifold × E ↦ A.immersion q.1 + q.2)
      {q | q.1 ∈ W ∧ q ∈ TauCeti.normalTube IP A.immersion δ})
    {z : E} {v w : A.manifold}
    (hv : v ∈ W) (hdv : dist z (A.immersion v) < δ)
    (hnv : z - A.immersion v ∈ TauCeti.normalSubspace IP A.immersion v)
    (hw : w ∈ W) (hdw : dist z (A.immersion w) < δ)
    (hnw : z - A.immersion w ∈ TauCeti.normalSubspace IP A.immersion w) : v = w := by
  have htube (y) (hy : y ∈ W) (hd : dist z (A.immersion y) < δ)
      (hn : z - A.immersion y ∈ TauCeti.normalSubspace IP A.immersion y) :
      (y, z - A.immersion y) ∈ {q : A.manifold × E |
        q.1 ∈ W ∧ q ∈ TauCeti.normalTube IP A.immersion δ} :=
    ⟨hy, TauCeti.mem_normalTube.mpr ⟨hn, by rwa [dist_eq_norm] at hd⟩⟩
  exact congrArg Prod.fst (hi (htube _ hv hdv hnv) (htube _ hw hdw hnw)
    (show A.immersion v + (z - A.immersion v) =
      A.immersion w + (z - A.immersion w) by rw [add_sub_cancel, add_sub_cancel]))

/-- A moving-normal retraction is the unique closest point projection onto its sheet
near each point of the sheet. The competing points range over the entire patch `U`. -/
public theorem normalRetraction_eventually_nearest
    {U : Set A.manifold} {t : Set E} {p : E → A.manifold}
    (hU : IsOpen U) (ht : IsOpen t) (himg : A.immersion '' U ⊆ t)
    (hp : ContMDiffOn 𝓘(ℝ, E) IP ∞ p t)
    (hl : ∀ w ∈ U, p (A.immersion w) = w)
    (hn : ∀ z ∈ t, p z ∈ U ∧ z - A.immersion (p z) ∈
      TauCeti.normalSubspace IP A.immersion (p z))
    {x : A.manifold} (hx : x ∈ U) :
    ∀ᶠ z in 𝓝 (A.immersion x), z ∈ t ∧ ∀ w ∈ U, w ≠ p z →
      dist z (A.immersion (p z)) < dist z (A.immersion w) := by
  have hf : ContMDiff IP 𝓘(ℝ, E) 2 A.immersion := A.contMDiff_immersion.of_le (by simp)
  have : IsManifold IP 2 A.manifold := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨W, hW, hxW, δ, hδ, hi, _⟩ :=
    TauCeti.exists_injOn_isOpen_image_normalTube hf A.injective_mfderiv_immersion x
  let : LocallyCompactSpace A.manifold := ChartedSpace.locallyCompactSpace Plane A.manifold
  obtain ⟨K, hK, hxK, hsub⟩ := exists_compact_subset (hU.inter hW) ⟨hx, hxW⟩
  have hxt := ht.mem_nhds (himg (mem_image_of_mem _ hx))
  have hp' := hp.continuousOn.continuousAt hxt
  obtain ⟨r, hr, hinto⟩ := Metric.mem_nhds_iff.mp (hp'.preimage_mem_nhds
    (show interior K ∈ 𝓝 (p (A.immersion x)) by rw [hl x hx]; exact isOpen_interior.mem_nhds hxK))
  have hdist : ContinuousAt (fun z ↦ dist z (A.immersion (p z))) (A.immersion x) :=
    continuousAt_id.dist (A.continuous_immersion.continuousAt.comp hp')
  have hsmall : ∀ᶠ z in 𝓝 (A.immersion x), dist z (A.immersion (p z)) < δ :=
    hdist.eventually (Iio_mem_nhds (by simp [hl x hx, hδ]))
  filter_upwards [hxt, ball_mem_nhds (A.immersion x) (half_pos hr), hsmall] with z hz hzx hlt
  have hpK : p z ∈ interior K := hinto (ball_subset_ball (half_le_self hr.le) hzx)
  have hnear (w : A.manifold) (hw : w ∈ U) (h : dist z (A.immersion w) ≤
      dist z (A.immersion x)) : w ∈ interior K := by
    rw [← hl w hw]
    apply hinto
    apply mem_ball.mpr
    have hxz := mem_ball.mp hzx
    exact (dist_triangle _ z _).trans_lt (by rw [dist_comm _ z]; linarith)
  have huniq (w : A.manifold) (hw : w ∈ interior K)
      (hm : IsMinOn (fun v ↦ dist z (A.immersion v)) K w) : w = p z := by
    have hw' := A.normal_of_local_min (hm.isLocalMin (mem_interior_iff_mem_nhds.mp hw))
    have hwδ : dist z (A.immersion w) < δ := (hm (interior_subset hpK)).trans_lt hlt
    exact A.eq_of_normal_displacements hi (hsub (interior_subset hw)).2 hwδ hw'
      (hsub (interior_subset hpK)).2 hlt (hn z hz).2
  obtain ⟨m, hmK, hm⟩ := hK.exists_isMinOn ⟨x, interior_subset hxK⟩
    (continuous_const.dist A.continuous_immersion :
      Continuous (fun v ↦ dist z (A.immersion v))).continuousOn
  have he := huniq m (hnear m (hsub hmK).1 (hm (interior_subset hxK))) hm
  rw [he] at hm
  refine ⟨hz, fun w hw hne ↦ lt_of_not_ge fun hle ↦ hne ?_⟩
  exact huniq w (hnear w hw (hle.trans (hm (interior_subset hxK))))
    (fun _ hv ↦ hle.trans (hm hv))

/-- In any prescribed sheet neighbourhood there is a smooth unique nearest-point
projection. A normal vector of length less than `δ` based in the patch and ending in
the projection domain recovers its base. -/
public theorem exists_nearest_projection_on_sheet {O : Set A.manifold}
    (ho : IsOpen O) {x : A.manifold} (hx : x ∈ O) :
    ∃ (U : Set A.manifold) (t : Set E) (p : E → A.manifold) (δ : ℝ),
      IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ IsOpen t ∧ A.immersion '' U ⊆ t ∧ 0 < δ ∧
      ContMDiffOn 𝓘(ℝ, E) IP ∞ p t ∧ (∀ y ∈ U, p (A.immersion y) = y) ∧
      ∀ z ∈ t, p z ∈ U ∧
        z - A.immersion (p z) ∈ TauCeti.normalSubspace IP A.immersion (p z) ∧
        (∀ w ∈ U, w ≠ p z → dist z (A.immersion (p z)) < dist z (A.immersion w)) ∧
        ∀ w ∈ U, dist z (A.immersion w) < δ →
          z - A.immersion w ∈ TauCeti.normalSubspace IP A.immersion w → p z = w := by
  obtain ⟨V, hV, hxV, s, hs, _, him, p, hp, hl, hn⟩ :=
    exists_normalRetraction_atlas_immersion A x
  have hf : ContMDiff IP 𝓘(ℝ, E) 2 A.immersion := A.contMDiff_immersion.of_le (by simp)
  have : IsManifold IP 2 A.manifold := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨W, hW, hxW, δ, hδ, hi, _⟩ :=
    TauCeti.exists_injOn_isOpen_image_normalTube hf A.injective_mfderiv_immersion x
  let U := V ∩ W ∩ O
  have hU : IsOpen U := (hV.inter hW).inter ho
  let t := interior {z | (z ∈ s ∧ ∀ w ∈ V, w ≠ p z →
    dist z (A.immersion (p z)) < dist z (A.immersion w)) ∧ p z ∈ U ∧
    dist z (A.immersion (p z)) < δ}
  have hsub : t ⊆ s := fun _ hz ↦ (interior_subset hz).1.1
  refine ⟨U, t, p, δ, hU, ⟨⟨hxV, hxW⟩, hx⟩, inter_subset_right, isOpen_interior,
    ?_, hδ, hp.mono hsub, fun y hy ↦ hl y hy.1.1, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    apply mem_interior_iff_mem_nhds.mpr
    have hyV : y ∈ V := hy.1.1
    have hc := hp.continuousOn.continuousAt (hs.mem_nhds (him (mem_image_of_mem _ hyV)))
    have hd : ContinuousAt (fun z ↦ dist z (A.immersion (p z))) (A.immersion y) :=
      continuousAt_id.dist (A.continuous_immersion.continuousAt.comp hc)
    exact (A.normalRetraction_eventually_nearest hV hs him hp hl hn hyV).and
      ((hc.eventually (hU.eventually_mem (by rwa [hl y hyV]))).and
        (hd.eventually (Iio_mem_nhds (by simp [hl y hyV, hδ]))))
  intro z hz
  obtain ⟨⟨hzs, hmin⟩, hpU, hdist⟩ := interior_subset hz
  refine ⟨hpU, (hn z hzs).2, fun w hw ↦ hmin w hw.1.1, ?_⟩
  intro w hw hd hw'
  exact A.eq_of_normal_displacements hi hpU.1.2 hdist (hn z hzs).2 hw.1.2 hd hw'

end LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas
