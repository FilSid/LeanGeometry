module

public import LeanGeometry.Ilmanen1995.MaterialCutComponents
public import LeanGeometry.Ilmanen1995.SmoothRiemannianDiskDouble
import all LeanGeometry.Ilmanen1995.BlowupAtlasRadialPunctureFilling
import all LeanGeometry.Ilmanen1995.MaterialComponents
import LeanGeometry.Ilmanen1995.SmoothOneManifoldCircles
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.Morse.Deformation
import TauCeti.Geometry.Manifold.RegularValue.Level
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A smooth collar around a component of a regular material cut

For a regular sublevel `f ≤ s`, parametrize the corresponding component of
`f = s` by a periodic immersion `γ`. Starting at `γ (arg z)`, flow for time
`δ * (3 / 2 - ‖z‖)` at unit rate of decrease of `f`. Thus `f` recovers the
radius, and flowing back for time `f x - s` recovers the boundary point.
These two smooth maps prove injectivity of the collar and of its differential.
The same radius bound on compact subsets controls the outer end of the collar.
-/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function Set Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "IL" => 𝓘(ℝ, Fin 1 → ℝ)
local notation "J" => Ioc (0 : ℝ) (2 * Real.pi)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    {f : M → ℝ} {s : ℝ} {m : ℕ}

omit [TopologicalSpace M] [ChartedSpace Plane M] in
/-- Recovering both the radius and a regular periodic curve determines a
point of the annulus, including at the branch cut of the principal argument. -/
private theorem injOn_of_polar {γ : ℝ → M} {R : M → ℝ} {π : M → M} {ψ : ℂ → M}
    (hper : Periodic γ (2 * Real.pi)) (hi : InjOn γ J)
    (hR : ∀ z ∈ collarAnnulus, R (ψ z) = ‖z‖)
    (hπ : ∀ z ∈ collarAnnulus, π (ψ z) = γ z.arg) : InjOn ψ collarAnnulus := by
  intro z hz w hw h
  have hn : ‖z‖ = ‖w‖ := by rw [← hR z hz, ← hR w hw, h]
  have ha : z.arg = w.arg := eq_of_periodic_injOn_Ioc hper hi
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩ (by rw [← hπ z hz, ← hπ w hw, h])
  calc
    z = (‖z‖ : ℂ) * Complex.exp (z.arg * Complex.I) := (Complex.norm_mul_exp_arg_mul_I z).symm
    _ = w := by rw [hn, ha, Complex.norm_mul_exp_arg_mul_I]

private theorem injective_polar_deriv {z : ℂ} (hz : z ≠ 0)
    {θ : ℂ → ℝ} (hθ : ContDiffAt ℝ ∞ θ z)
    (hpol : ∀ᶠ w in 𝓝 z, w = (‖w‖ : ℂ) * Complex.exp (θ w * Complex.I))
    {v w : TangentSpace IC z}
    (hr : mfderiv IC IR norm z v = mfderiv IC IR norm z w)
    (ha : mfderiv IC IR θ z v = mfderiv IC IR θ z w) : v = w := by
  let p : ℂ → Plane := fun z ↦ (‖z‖, θ z)
  let q : Plane → ℂ := fun x ↦ (x.1 : ℂ) * Complex.exp (x.2 * Complex.I)
  have hq : ContDiff ℝ ∞ q :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
      (((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp)
  have hr' : DifferentiableAt ℝ norm z :=
    (contDiffAt_norm ℝ (n := ∞) hz).differentiableAt (by simp)
  have hp := hr'.hasFDerivAt.prodMk (hθ.differentiableAt (by simp)).hasFDerivAt
  have he : id =ᶠ[𝓝 z] q ∘ p := hpol
  have hvinj : Injective (fderiv ℝ p z) := by
    have hd := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_id, fderiv_comp z (hq.differentiable (by simp) _) hp.differentiableAt] at hd
    exact LeftInverse.injective (f := fderiv ℝ p z) (g := fderiv ℝ q (p z))
      fun x ↦ (DFunLike.congr_fun hd x).symm
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).injective
  apply hvinj
  rw [mfderiv_eq_fderiv] at hr ha
  unfold p
  rw [hp.fderiv]
  exact Prod.ext hr ha

private theorem isLocalDiffeomorphOn_of_polar [IsManifold IP ∞ M]
    {γ : ℝ → M} {R : M → ℝ} {π : M → M} {ψ : ℂ → M}
    (hγ : ContMDiff IR IP ∞ γ) (hper : Periodic γ (2 * Real.pi))
    (hi : ∀ t, Injective (mfderiv IR IP γ t))
    (hRs : ContMDiff IP IR ∞ R) (hπs : ContMDiff IP IP ∞ π)
    (hR : ∀ z ∈ collarAnnulus, R (ψ z) = ‖z‖)
    (hπ : ∀ z ∈ collarAnnulus, π (ψ z) = γ z.arg)
    (hψ : ContMDiffOn IC IP ∞ ψ collarAnnulus) :
    IsLocalDiffeomorphOn IC IP ∞ ψ collarAnnulus := by
  rintro ⟨z, hz⟩
  refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hψ isOpen_collarAnnulus hz
    BoundarylessManifold.isInteriorPoint (by simp) ?_ (by simp [Module.finrank_prod])
  intro v w h
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith [hz.1])
  obtain ⟨θ, hθ, hpol, _⟩ := hasSmoothLocalAngle_at_complex hz0
  have hd := (hψ.contMDiffAt (isOpen_collarAnnulus.mem_nhds hz)).mdifferentiableAt (by simp)
  have hre : norm =ᶠ[𝓝 z] R ∘ ψ := by
    filter_upwards [isOpen_collarAnnulus.mem_nhds hz] with x hx using (hR x hx).symm
  have him : γ ∘ θ =ᶠ[𝓝 z] π ∘ ψ := by
    filter_upwards [isOpen_collarAnnulus.mem_nhds hz, hpol] with x hx hpolar
    exact (periodic_apply_eq_arg_of_polar hper (norm_pos_iff.mp (by linarith [hx.1])) hpolar).symm.trans
      (hπ x hx).symm
  refine injective_polar_deriv hz0 hθ hpol ?_ ?_
  · rw [hre.mfderiv_eq, mfderiv_comp z (hRs.mdifferentiableAt (by simp)) hd]
    simp only [ContinuousLinearMap.comp_apply, h]
  apply hi (θ z)
  have hγθ : mfderiv IC IP (γ ∘ θ) z v = mfderiv IC IP (γ ∘ θ) z w := by
    rw [him.mfderiv_eq, mfderiv_comp z (hπs.mdifferentiableAt (by simp)) hd]
    simp only [ContinuousLinearMap.comp_apply, h]
  rw [mfderiv_comp z (hγ.mdifferentiableAt (by simp))
    (hθ.contMDiffAt.mdifferentiableAt (by simp))] at hγθ
  exact hγθ


variable [T2Space M] [IsManifold IP ∞ M]

private theorem exists_flow_near_level (hf : ContMDiff IP IR ∞ f)
    (hK : IsCompact {x : M | f x = s}) (hreg : ∀ x, f x = s → mvfderiv IP f x ≠ 0) :
    ∃ (φ : Flow ℝ M) (δ : ℝ), 0 < δ ∧
      ContMDiff ((IR).prod IP) IP ∞ (fun p : ℝ × M ↦ φ p.1 p.2) ∧
      (∀ x, Antitone fun t ↦ f (φ t x)) ∧
      ∀ x, f x = s → ∀ t ∈ Ioo (-δ) δ, f (φ t x) = s - t := by
  obtain ⟨φ, hφ, ha, U, hU, hi, hv⟩ :=
    TauCeti.exists_flow_apply_eq_sub_of_isCompact hf hK
      (fun x hx ↦ TauCeti.mvfderiv_eq_zero_iff.not.mp (hreg x hx))
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ {x : M | f x = s}, φ t x ∈ U :=
    hK.eventually_forall_of_forall_eventually fun x hx ↦
      (φ.continuous continuous_fst continuous_snd).continuousAt.preimage_mem_nhds
        (hU.mem_nhds (by simpa using hi hx))
  obtain ⟨δ, hd, hδ⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨φ, δ, hd, hφ, ha, fun x hx t ht ↦ ?_⟩
  have hs (q : ℝ) (hq : q ∈ Ioo (-δ) δ) : φ q x ∈ U :=
    hδ (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hq) x hx
  rcases le_total 0 t with ht' | ht'
  · rw [hv x 0 t ht' (fun q hq ↦ hs q ⟨by linarith [hq.1], hq.2.trans_lt ht.2⟩),
      φ.map_zero_apply, hx, sub_zero]
  have hv' := hv x t 0 ht' (fun q hq ↦ hs q ⟨ht.1.trans_le hq.1, by linarith [hq.2]⟩)
  rw [φ.map_zero_apply, hx] at hv'
  linarith

private theorem exists_periodic_boundary_curve
    (hf : ContMDiff IP IR ∞ f) (hK : IsCompact {x : M | f x = s})
    (hreg : ∀ x, f x = s → mvfderiv IP f x ≠ 0)
    (h : HasMaterialCutTopology {x : M | f x ≤ s} {x : M | f x = s} m)
    (c : ConnectedComponents ↥{x : M | f x ≤ s}) :
    ∃ γ : ℝ → M, ContMDiff IR IP ∞ γ ∧ Periodic γ (2 * Real.pi) ∧
      (∀ t, Injective (mfderiv IR IP γ t)) ∧ InjOn γ J ∧
      range γ = materialComponent c ∩ {x : M | f x = s} := by
  have hv : TauCeti.IsRegularValue IP IR f s :=
    TauCeti.isRegularValue_iff.mpr fun x hx ↦
      TauCeti.isRegularPoint_iff_mvfderiv_ne_zero.mpr (hreg x hx)
  have hd : Module.finrank ℝ Plane - Module.finrank ℝ ℝ = 1 := by simp [Module.finrank_prod]
  have hs : ∀ x : M, f x = s → ContMDiffAt IP IR ∞ f x := fun x _ ↦ hf x
  let L := {x : M // f x = s}
  let _ : ChartedSpace (Fin 1 → ℝ) L :=
    TauCeti.regularLevelChartedSpace (fun x hx ↦ (hs x hx).of_le (by simp)) hv hd
  have : IsManifold IL ∞ L := TauCeti.isManifold_regularLevel (by simp) hs hv hd
  have : CompactSpace L := isCompact_iff_compactSpace.mp hK
  obtain ⟨_, g, hg⟩ := exists_smooth_periodic_immersions_of_compact_1d (L₀ := L)
  have he := TauCeti.isSmoothEmbedding_coe_regularLevel (by simp) hs hv hd
  obtain ⟨_, _, _, _, _, _, i, hi⟩ := h
  obtain ⟨d, hd'⟩ := hi.2 c
  obtain ⟨hgs, hper, hdg, hinj, him⟩ := hg d
  let γ : ℝ → M := Subtype.val ∘ g d
  refine ⟨γ, he.contMDiff.comp hgs, fun θ ↦ congrArg Subtype.val (hper θ), ?_,
    fun _ ha _ hb hab ↦ hinj ha hb (Subtype.ext hab), ?_⟩
  · intro t
    unfold γ
    rw [mfderiv_comp t (he.contMDiff.mdifferentiableAt (by simp))
      (hgs.mdifferentiableAt (by simp))]
    have hg' : Injective (mfderiv IR IL (g d) t) := by
      let F : ℝ →L[ℝ] (Fin 1 → ℝ) := mfderiv IR IL (g d) t
      have hn : F.toLinearMap ≠ 0 := fun h0 ↦ hdg t (ContinuousLinearMap.ext (fun x ↦
        DFunLike.congr_fun h0 x))
      have hFn := LinearMap.injective_of_ne_zero hn
      exact hFn
    exact (he.isImmersion.mfderiv_injective (by simp) _).comp hg'
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    have hmem : ConnectedComponents.mk (g d t) = d := by
      change g d t ∈ ConnectedComponents.mk ⁻¹' {d}
      rw [← him]
      obtain ⟨k, hk⟩ := exists_shift_mem_Ioc_two_pi t
      exact ⟨_, hk, hper.int_mul k t⟩
    refine ⟨(component_mem c (i (g d t).property)).mpr ?_, (g d t).property⟩
    exact (congrArg (continuous_inclusion i).connectedComponentsMap hmem).trans hd'
  rintro ⟨hx, hfx⟩
  have hmem : (⟨x, hfx⟩ : L) ∈ g d '' J := by
    rw [him]
    apply hi.1
    exact ((component_mem c (i hfx)).mp hx).trans hd'.symm
  obtain ⟨t, _, ht⟩ := hmem
  exact ⟨t, congrArg Subtype.val ht⟩

omit [T2Space M] [IsManifold IP ∞ M] [ChartedSpace Plane M] in
private theorem flow_mem_materialComponent (φ : Flow ℝ M)
    (hanti : ∀ x, Antitone fun t ↦ f (φ t x))
    {c : ConnectedComponents ↥{x : M | f x ≤ s}} {x : M} (hx : x ∈ materialComponent c)
    {t : ℝ} (ht : 0 ≤ t) : φ t x ∈ materialComponent c := by
  have hxA : x ∈ {x : M | f x ≤ s} := by obtain ⟨b, _, rfl⟩ := hx; exact b.property
  have h := (isPreconnected_Ici (a := (0 : ℝ))).image (fun t ↦ φ t x)
    (φ.continuous continuous_id continuous_const).continuousOn
  have hm : (fun t ↦ φ t x) '' Ici (0 : ℝ) ⊆ {x : M | f x ≤ s} := by
    rintro _ ⟨u, hu, rfl⟩
    exact (show f (φ u x) ≤ f x by simpa using hanti x (show 0 ≤ u from hu)).trans hxA
  have he : materialComponent c = connectedComponentIn {x : M | f x ≤ s} x := by
    rw [← (component_mem _ hxA).mp hx, materialComponent, connectedComponents_preimage_singleton,
      connectedComponentIn_eq_image hxA]
  rw [he]
  exact h.subset_connectedComponentIn ⟨0, le_rfl, φ.map_zero_apply x⟩ hm ⟨t, ht, rfl⟩

omit [T2Space M] [IsManifold IP ∞ M] [ChartedSpace Plane M] in
private theorem proper_of_radial_bound {D : Set M} {ψ : ℂ → M} {R : M → ℝ}
    (hc : Continuous R) (hR : ∀ w ∈ collarAnnulus, R (ψ w) = ‖w‖)
    (hb : ∀ x ∈ D, R x ≤ 3 / 2) (K : Set M) (hK : IsCompact K)
    (hi : K ⊆ D ∪ ψ '' collarAnnulus) :
    ∃ r : ℝ, r < 9 / 4 ∧ ∀ w : ℂ, r ≤ ‖w‖ → ‖w‖ < 9 / 4 → ψ w ∉ K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by norm_num, by simp⟩
  obtain ⟨x, hx, hm⟩ := hK.exists_isMaxOn hne hc.continuousOn
  have hlt : R x < 9 / 4 := by
    rcases hi hx with hd | ⟨w, hw, rfl⟩
    · linarith [hb x hd]
    rw [hR w hw]
    exact hw.2
  obtain ⟨r, hr, hr'⟩ := exists_between (max_lt (by norm_num : (1 : ℝ) < 9 / 4) hlt)
  refine ⟨r, hr', fun w hw hw' hmem ↦ ?_⟩
  have hu : R (ψ w) ≤ R x := hm hmem
  rw [hR w ⟨(le_max_left _ _).trans_lt (hr.trans_le hw), hw'⟩] at hu
  exact not_lt_of_ge hu ((le_max_right _ _).trans_lt (hr.trans_le hw))

variable [SecondCountableTopology M]

private theorem exists_collaredRegion_of_polar
    (hf : Continuous f)
    (h : HasMaterialCutTopology {x : M | f x ≤ s} {x : M | f x = s} m)
    (c : ConnectedComponents ↥{x : M | f x ≤ s}) {R : M → ℝ} {ψ : ℂ → M}
    (hc : Continuous R) (hR : ∀ w ∈ collarAnnulus, R (ψ w) = ‖w‖)
    (hb : ∀ x ∈ materialComponent c, R x ≤ 3 / 2)
    (hcov : materialComponent c ∩ {x : M | f x = s} ⊆ ψ '' collarAnnulus)
    (hm : ∀ w ∈ collarAnnulus, ‖w‖ ≤ 3 / 2 → ψ w ∈ materialComponent c)
    (hψ : ContMDiffOn IC IP ∞ ψ collarAnnulus)
    (hI : InjOn ψ collarAnnulus) (hD : IsLocalDiffeomorphOn IC IP ∞ ψ collarAnnulus) :
    ∃ C : CollaredRegion M, C.SigmaBar = materialComponent c := by
  let U := materialComponent c ∪ ψ '' collarAnnulus
  have hU : IsOpen U := by
    have : Finite (ConnectedComponents ↥{x : M | f x ≤ s}) := h.2.1
    have hle : {x : M | f x < s} ⊆ {x : M | f x ≤ s} := fun x hx ↦ (show f x < s from hx).le
    have he : U = (materialComponent c ∩ {x : M | f x < s}) ∪ ψ '' collarAnnulus := by
      refine Subset.antisymm ?_ (union_subset_union_left _ inter_subset_left)
      rintro x (hx | hx)
      · have hfx : f x ≤ s := by obtain ⟨b, _, rfl⟩ := hx; exact b.property
        exact hfx.eq_or_lt.elim (fun he ↦ Or.inr (hcov ⟨hx, he⟩)) (fun ht ↦ Or.inl ⟨hx, ht⟩)
      exact Or.inr hx
    rw [he]
    exact (open_component_part (isOpen_lt hf continuous_const) hle c).union
      (hD.isLocalHomeomorphOn.isOpen_image isOpen_collarAnnulus)
  refine ⟨{
    U := U
    SigmaBar := materialComponent c
    hU_open := hU
    hSigma_compact := h.isCompact_materialComponent c
    hSigma_conn := (h.isPathConnected_materialComponent c).isConnected
    hSigma_sub := subset_union_left
    ψ := ψ
    hψ_maps := fun w hw ↦ Or.inr ⟨w, hw, rfl⟩
    hψ_emb := ?_
    hψ_smooth := hψ
    ψ_inv := invFunOn ψ collarAnnulus
    hψ_left := fun _ hw ↦ hI.leftInvOn_invFunOn hw
    hψ_right := ?_
    hψ_inv_smooth := hD.contMDiffOn_invFunOn isOpen_collarAnnulus hI
    hψ_cover := rfl
    hψ_inter := ?_
    hψ_proper := proper_of_radial_bound hc hR hb
  }, rfl⟩
  · let e := hD.partialDiffeomorphOfInjOn isOpen_collarAnnulus hI
    apply IsOpenEmbedding.of_comp _ hU.isOpenEmbedding_subtypeVal
    have he : IsOpenEmbedding (e.source.domRestrict e) :=
      e.toOpenPartialHomeomorph.isOpenEmbedding_restrict
    change IsOpenEmbedding (collarAnnulus.domRestrict ψ)
    rw [← hD.partialDiffeomorphOfInjOn_source isOpen_collarAnnulus hI]
    simpa only [e, IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn] using he
  · rintro _ ⟨w, hw, rfl⟩
    rw [hI.leftInvOn_invFunOn hw]
  ext x
  constructor
  · rintro ⟨hx, w, hw, rfl⟩
    exact ⟨w, ⟨hw.1, by rw [← hR w hw]; exact hb _ hx⟩, rfl⟩
  rintro ⟨w, hw, rfl⟩
  have hw' : w ∈ collarAnnulus := ⟨hw.1, by linarith [hw.2]⟩
  exact ⟨hm w hw' hw.2, w, hw', rfl⟩

omit [T2Space M] [IsManifold IP ∞ M] [SecondCountableTopology M] in
private theorem smooth_polar_flow {φ : Flow ℝ M} {γ : ℝ → M} (δ : ℝ)
    (hφ : ContMDiff ((IR).prod IP) IP ∞ (fun p : ℝ × M ↦ φ p.1 p.2))
    (hγ : ContMDiff IR IP ∞ γ) (hper : Periodic γ (2 * Real.pi)) :
    ContMDiffOn IC IP ∞ (fun z : ℂ ↦ φ (δ * (3 / 2 - ‖z‖)) (γ z.arg)) collarAnnulus := by
  intro z hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith [hz.1])
  obtain ⟨θ, hθ, hpol, _⟩ := hasSmoothLocalAngle_at_complex hz0
  have ht : ContDiffAt ℝ ∞ (fun z : ℂ ↦ δ * (3 / 2 - ‖z‖)) z :=
    contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_norm ℝ hz0))
  have hpair := ht.contMDiffAt.prodMk ((hγ (θ z)).comp z hθ.contMDiffAt)
  apply ContMDiffAt.contMDiffWithinAt
  refine (hφ.contMDiffAt.comp z hpair).congr_of_eventuallyEq ?_
  filter_upwards [hpol, isOpen_collarAnnulus.mem_nhds hz] with w hw hw'
  exact congrArg (φ (δ * (3 / 2 - ‖w‖)))
    (periodic_apply_eq_arg_of_polar hper (norm_pos_iff.mp (by linarith [hw'.1])) hw)

omit [T2Space M] [IsManifold IP ∞ M] [SecondCountableTopology M] [ChartedSpace Plane M] in
private theorem range_subset_polar_flow (φ : Flow ℝ M) {γ : ℝ → M} (δ : ℝ)
    (hper : Periodic γ (2 * Real.pi)) :
    range γ ⊆ (fun z : ℂ ↦ φ (δ * (3 / 2 - ‖z‖)) (γ z.arg)) '' collarAnnulus := by
  rintro _ ⟨t, rfl⟩
  let z : ℂ := ((3 / 2 : ℝ) : ℂ) * Complex.exp (t * Complex.I)
  have hz : ‖z‖ = 3 / 2 := by norm_num [z, Complex.norm_exp_ofReal_mul_I]
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have ha := periodic_apply_eq_arg_of_polar hper hz0 (θ := t) (by rw [hz])
  refine ⟨z, ⟨by linarith, by linarith⟩, ?_⟩
  dsimp only
  rw [hz, ha, sub_self, mul_zero, Flow.map_zero_apply]

/-- Each component of a material cut given by a regular sublevel has a smooth
annular collar. The flow carries the boundary circle to nearby level sets.
The component count may be arbitrary. -/
public theorem HasMaterialCutTopology.exists_collaredRegion_of_regular_sublevel
    (h : HasMaterialCutTopology {x : M | f x ≤ s} {x : M | f x = s} m)
    (hf : ContMDiff IP IR ∞ f) (hreg : ∀ x, f x = s → mvfderiv IP f x ≠ 0)
    (c : ConnectedComponents ↥{x : M | f x ≤ s}) :
    ∃ C : CollaredRegion M, C.SigmaBar = materialComponent c := by
  have hK : IsCompact {x : M | f x = s} := by
    obtain ⟨T, hT, _⟩ := h.1
    have hc : IsCompact {x : M | f x ≤ s} := hT ▸ T.isCompact_carrier
    exact hc.of_isClosed_subset (isClosed_eq hf.continuous continuous_const)
      (fun x hx ↦ (show f x = s from hx).le)
  obtain ⟨φ, δ, hd, hφ, ha, hv⟩ := exists_flow_near_level hf hK hreg
  obtain ⟨γ, hγ, hper, hi, hinj, hγr⟩ := exists_periodic_boundary_curve hf hK hreg h c
  let ψ := fun z : ℂ ↦ φ (δ * (3 / 2 - ‖z‖)) (γ z.arg)
  let R := fun x : M ↦ (f x - s) / δ + 3 / 2
  let π := fun x : M ↦ φ (f x - s) x
  have hmem (t : ℝ) : γ t ∈ materialComponent c ∩ {x : M | f x = s} := by
    rw [← hγr]
    exact mem_range_self t
  have hval (z : ℂ) (hz : z ∈ collarAnnulus) : f (ψ z) = s - δ * (3 / 2 - ‖z‖) := by
    apply hv _ (hmem z.arg).2
    constructor
    · nlinarith [hz.2]
    nlinarith [hz.1]
  have hR (z : ℂ) (hz : z ∈ collarAnnulus) : R (ψ z) = ‖z‖ := by
    unfold R
    rw [hval z hz]
    field_simp
    ring
  have hπ (z : ℂ) (hz : z ∈ collarAnnulus) : π (ψ z) = γ z.arg := by
    unfold π
    rw [hval z hz]
    unfold ψ
    rw [← Flow.map_add, show s - δ * (3 / 2 - ‖z‖) - s + δ * (3 / 2 - ‖z‖) = 0 by ring,
      Flow.map_zero_apply]
  have hRs : ContMDiff IP IR ∞ R := ((hf.sub contMDiff_const).div_const δ).add contMDiff_const
  have hπs : ContMDiff IP IP ∞ π := hφ.comp ((hf.sub contMDiff_const).prodMk contMDiff_id)
  have hψ : ContMDiffOn IC IP ∞ ψ collarAnnulus := smooth_polar_flow δ hφ hγ hper
  refine exists_collaredRegion_of_polar hf.continuous h c hRs.continuous hR ?_ ?_ ?_ hψ
    (injOn_of_polar hper hinj hR hπ) (isLocalDiffeomorphOn_of_polar hγ hper hi hRs hπs hR hπ hψ)
  · rintro _ ⟨b, _, rfl⟩
    exact add_le_of_nonpos_left (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (show f b ≤ s from b.property)) hd.le)
  · rw [← hγr]
    exact range_subset_polar_flow φ δ hper
  intro w _ hw
  exact flow_mem_materialComponent φ ha (hmem w.arg).1 (mul_nonneg hd.le (sub_nonneg.mpr hw))

/-- A regular spherical cut on a smooth slice gives a collared region for each
material component, with no assumption that the entire cut is connected. -/
public theorem IsCoveringMaterialCut.exists_collaredRegion_materialComponent
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace M] [MeasurableSpace E] [BorelSpace E]
    {S : ProperImmersedSurfaceSlice M E} {p : E} {a r : ℝ}
    (h : S.IsCoveringMaterialCut p a r m) (hS : ContMDiff IP 𝓘(ℝ, E) ∞ S.position)
    (c : ConnectedComponents ↥(S.position ⁻¹' Metric.closedBall p r)) :
    ∃ C : CollaredRegion M, C.SigmaBar = materialComponent c := by
  let ρ := fun x ↦ ‖S.position x - p‖ ^ 2
  have hSq : ContDiff ℝ ∞ (fun x : E ↦ ‖x - p‖ ^ 2) := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hρ : ContMDiff IP IR ∞ ρ := hSq.contMDiff.comp hS
  have hreg (x : M) (hx : ρ x = r ^ 2) : mvfderiv IP ρ x ≠ 0 := by
    obtain ⟨j, hj⟩ := S.cover x
    exact S.mvfderiv_ne_zero_of_native_fderiv ((hρ x).mdifferentiableAt (by simp)) j hj
      (h.2.1 j x hj hx)
  have hr : 0 ≤ r := by linarith [h.1.1, h.1.2]
  have hA : {x : M | ρ x ≤ r ^ 2} = S.position ⁻¹' Metric.closedBall p r := by
    ext x
    change ‖S.position x - p‖ ^ 2 ≤ r ^ 2 ↔ dist (S.position x) p ≤ r
    rw [dist_eq_norm, sq_le_sq₀ (norm_nonneg _) hr]
  have hB : {x : M | ρ x = r ^ 2} = S.position ⁻¹' Metric.sphere p r := by
    ext x
    change ‖S.position x - p‖ ^ 2 = r ^ 2 ↔ dist (S.position x) p = r
    rw [dist_eq_norm, sq_eq_sq₀ (norm_nonneg _) hr]
  have ht : HasMaterialCutTopology {x : M | ρ x ≤ r ^ 2} {x : M | ρ x = r ^ 2} m := by
    rw [hA, hB]
    exact h.2.2.1
  revert c
  rw [← hA]
  exact ht.exists_collaredRegion_of_regular_sublevel hρ hreg

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
