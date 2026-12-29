module

public import LeanGeometry.Geometry.Complex.ClosedForms
import LeanGeometry.Geometry.Kahler.GlobalPotential
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Local coordinates for a holomorphic retraction

A retraction onto a regular fiber of a holomorphic map gives a local
holomorphic slice transverse to that fiber. The construction first uses the
implicit function theorem on the fiber and then inverts the map consisting of
the base coordinates and the vertical coordinates of the retraction. -/

public section

namespace KAWA

open Function Filter Set
open scoped ContDiff Manifold Topology

/-- A retraction onto a regular zero fiber is a projection in local product
coordinates. The differential of the map to the base must be a split surjection. -/
theorem exists_local_retraction_coordinates {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {r : WithTop ℕ∞} (hr : r ≠ 0) {Z : E → F} {R : E → E} {x : E}
    (hZ : ContDiffAt 𝕜 r Z x) (hR : ContDiffAt 𝕜 r R x)
    (hs : Surjective (fderiv 𝕜 Z x)) (hc : (fderiv 𝕜 Z x).ker.ClosedComplemented)
    (hx : Z x = 0) (hzero : ∀ᶠ y in 𝓝 x, Z (R y) = 0)
    (hfix : ∀ᶠ y in 𝓝 x, Z y = 0 → R y = y) :
    ∃ e : OpenPartialHomeomorph E (F × (fderiv 𝕜 Z x).ker),
      x ∈ e.source ∧ e x = (0, 0) ∧ ContDiffAt 𝕜 r e x ∧
        ContDiffAt 𝕜 r e.symm (0, 0) ∧ (∀ y, (e y).1 = Z y) ∧
        ∀ᶠ y in 𝓝 x, R y ∈ e.source ∧ e (R y) = (0, (e y).2) := by
  let A := fderiv 𝕜 Z x
  let B := fderiv 𝕜 R x
  have hRx : R x = x := hfix.self_of_nhds hx
  have hA : A.range = ⊤ := LinearMap.range_eq_top.mpr hs
  have hA' := hZ.hasStrictFDerivAt_fderiv hr
  have hB' : HasFDerivAt R B x := (hR.differentiableAt hr).hasFDerivAt
  -- The zero fiber is parametrized by a map whose derivative includes the kernel.
  let S := hA'.implicitFunctionOfComplemented Z A hA hc 0
  have hS0 : S 0 = x := by
    simpa only [S, hx] using hA'.implicitFunctionOfComplemented_apply_image hA hc
  have hDS : HasFDerivAt S A.ker.subtypeL 0 := by
    simpa only [S, hx] using (hA'.to_implicitFunctionOfComplemented hA hc).hasFDerivAt
  have hSZ : ∀ᶠ v in 𝓝 (0 : A.ker), Z (S v) = 0 := by
    have ht : Tendsto (fun v : A.ker ↦ ((0 : F), v)) (𝓝 0) (𝓝 (Z x, (0 : A.ker))) := by
      rw [hx]
      exact (continuous_const.prodMk continuous_id).continuousAt
    exact ht.eventually (hA'.map_implicitFunctionOfComplemented_eq hA hc)
  have hRS : R ∘ S =ᶠ[𝓝 (0 : A.ker)] S := by
    have ht : Tendsto S (𝓝 0) (𝓝 x) := hS0 ▸ hDS.continuousAt.tendsto
    filter_upwards [ht.eventually hfix, hSZ] with v hv hv'
    exact hv hv'
  have hBS : B.comp A.ker.subtypeL = A.ker.subtypeL := by
    have hd : HasFDerivAt R B (S 0) := hS0.symm ▸ hB'
    exact ((hd.comp 0 hDS).congr_of_eventuallyEq hRS.symm).unique hDS
  obtain ⟨p, hp⟩ := hc
  let C := p.comp B
  have hC (v : A.ker) : C v = v := by
    change p (B (v : E)) = v
    rw [show B (v : E) = (v : E) from DFunLike.congr_fun hBS v, hp]
  -- The base differential and the vertical differential now give complementary coordinates.
  let D := A.prod C
  have hDinj : Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro u hu
    have huA : A u = 0 := congrArg Prod.fst hu
    have huC : C u = 0 := congrArg Prod.snd hu
    let v : A.ker := ⟨u, huA⟩
    have hv : v = 0 := (hC v).symm.trans huC
    exact congrArg Subtype.val hv
  have hDsurj : Surjective D := by
    rintro ⟨t, v⟩
    obtain ⟨u, hu⟩ := hs t
    let q : A.ker := v - C u
    refine ⟨u + (q : E), Prod.ext ?_ ?_⟩
    · change A (u + (q : E)) = t
      rw [map_add, show A u = t from hu, A.apply_val_ker, add_zero]
    · change C (u + (q : E)) = v
      rw [map_add, hC, show q = v - C u from rfl, add_comm (C u), sub_add_cancel]
  let D' := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hDinj)
    (LinearMap.range_eq_top.mpr hDsurj)
  let G := fun y ↦ (Z y, p (R y - x))
  have hG : ContDiffAt 𝕜 r G x :=
    hZ.prodMk (p.contDiff.contDiffAt.comp x (hR.sub contDiffAt_const))
  have hG' : HasFDerivAt G D'.toContinuousLinearMap x := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hA'.hasFDerivAt.prodMk (p.hasFDerivAt.comp x (hB'.sub_const x))
  let e := hG.toOpenPartialHomeomorph G hG' hr
  have he : x ∈ e.source := hG.mem_toOpenPartialHomeomorph_source hG' hr
  have he0 : e x = (0, 0) := by
    change (Z x, p (R x - x)) = (0, 0)
    rw [hx, hRx, sub_self, map_zero]
  have he' : ContDiffAt 𝕜 r e.symm (0, 0) := by
    rw [← he0]
    exact hG.to_localInverse hG' hr
  have ht : Tendsto R (𝓝 x) (𝓝 x) := by
    simpa only [hRx] using hR.continuousAt.tendsto
  refine ⟨e, he, he0, hG, he', fun _ ↦ rfl, ?_⟩
  filter_upwards [ht.eventually (e.open_source.eventually_mem he), ht.eventually hfix,
    hzero] with y hy hyfix hyZ
  refine ⟨hy, ?_⟩
  change (Z (R y), p (R (R y) - x)) = (0, p (R y - x))
  rw [hyZ, hyfix hyZ]

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {Z : X → F} {R : X → X} {x : X}

/-- An analytic retraction onto the zero fiber of a submersion has a unique
local holomorphic section of the submersion through the specified zero
whose image lies in the retraction fiber.
It suffices to check the differentials in a single chart at that point. -/
theorem exists_holomorphic_local_section_of_retraction_at (a : Chart n X)
    (ha : x ∈ a.val.source) (hRc : ContinuousAt R x)
    (hZ : ContDiffAt ℂ ω (Z ∘ a.val.symm) (a.val x))
    (hR : ContDiffAt ℂ ω (a.val ∘ R ∘ a.val.symm) (a.val x))
    (hs : Surjective (fderiv ℂ (Z ∘ a.val.symm) (a.val x)))
    (hzero : ∀ᶠ y in 𝓝 x, Z (R y) = 0)
    (hfix : ∀ᶠ y in 𝓝 x, Z y = 0 → R y = y) (hx : Z x = 0) :
    ∃ (U : Set X) (L : F → X), IsOpen U ∧ x ∈ U ∧ L 0 = x ∧ ContinuousAt L 0 ∧
      (∀ e : Chart n X, x ∈ e.val.source → ContDiffAt ℂ ω (e.val ∘ L) 0) ∧
      (∀ᶠ t in 𝓝 0, Z (L t) = t ∧ R (L t) = x) ∧
      ∀ y ∈ U, R y = x → L (Z y) = y := by
  let := FiniteDimensional.completeSpace ℂ F
  let c := a.val x
  have hc : c ∈ a.val.target := a.val.map_source ha
  have hax : a.val.symm c = x := a.val.left_inv ha
  let f := Z ∘ a.val.symm
  let P := a.val ∘ R ∘ a.val.symm
  have hRx : R x = x := hfix.self_of_nhds hx
  have hRc0 : ContinuousAt R (a.val.symm c) := by rwa [hax]
  have hRc' := hRc0.comp (a.val.continuousAt_symm hc)
  have hnear : ∀ᶠ z in 𝓝 c, R (a.val.symm z) ∈ a.val.source :=
    hRc'.eventually_mem (a.val.open_source.mem_nhds (by rwa [Function.comp_apply, hax, hRx]))
  have htc : Tendsto a.val.symm (𝓝 c) (𝓝 x) := by
    simpa only [hax] using (a.val.continuousAt_symm hc).tendsto
  have hzero' : ∀ᶠ z in 𝓝 c, f (P z) = 0 := by
    filter_upwards [hnear, htc.eventually hzero] with z hz hz'
    change Z (a.val.symm (a.val (R (a.val.symm z)))) = 0
    rw [a.val.left_inv hz]
    exact hz'
  have hfix' : ∀ᶠ z in 𝓝 c, f z = 0 → P z = z := by
    filter_upwards [a.val.open_target.eventually_mem hc, htc.eventually hfix] with z hz hz' hf
    change a.val (R (a.val.symm z)) = z
    rw [hz' hf, a.val.right_inv hz]
  have hf0 : f c = 0 := by
    change Z (a.val.symm c) = 0
    rwa [hax]
  obtain ⟨e, he, he0, _, he', hFst, hcoord⟩ :=
    exists_local_retraction_coordinates (by simp) hZ hR hs
      (fderiv ℂ f c).ker_closedComplemented_of_finiteDimensional_range hf0 hzero' hfix'
  have hW : {z | z ∈ a.val.target ∧ z ∈ e.source ∧
      P z ∈ e.source ∧ e (P z) = (0, (e z).2)} ∈ 𝓝 c :=
    (a.val.open_target.eventually_mem hc).and ((e.open_source.eventually_mem he).and hcoord)
  obtain ⟨W, hWs, hWo, hWc⟩ := mem_nhds_iff.mp hW
  let l : F → Fin n → ℂ := fun t ↦ e.symm (t, 0)
  let L := a.val.symm ∘ l
  have hl0 : l 0 = c := by
    change e.symm (0, 0) = c
    rw [← he0, e.left_inv he]
  have hL0 : L 0 = x := by
    change a.val.symm (l 0) = x
    rwa [hl0]
  have hl : ContDiffAt ℂ ω l 0 :=
    he'.comp 0 (f := fun t : F ↦ (t, (0 : (fderiv ℂ f c).ker)))
      (contDiffAt_id.prodMk contDiffAt_const)
  have hL : ContinuousAt L 0 := by
    have h : l 0 ∈ a.val.target := hl0.symm ▸ hc
    exact (a.val.continuousAt_symm h).comp hl.continuousAt
  refine ⟨a.val.symm '' W, L, a.val.symm.isOpen_image_of_subset_source hWo ?_,
    ⟨c, hWc, hax⟩, hL0, hL, ?_, ?_, ?_⟩
  · exact fun z hz ↦ (hWs hz).1
  · intro q hq
    have hq' : a.val.symm c ∈ q.val.source := hax.symm ▸ hq
    have h := chart_change_contDiffAt a q hc hq'
    rw [← hl0] at h
    exact h.comp 0 hl
  · have ht : Tendsto l (𝓝 0) (𝓝 c) := by simpa only [hl0] using hl.continuousAt.tendsto
    have htarg : (0, 0) ∈ e.target := he0 ▸ e.map_source he
    have hprod : Tendsto (fun t : F ↦ (t, (0 : (fderiv ℂ f c).ker))) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hright : ∀ᶠ t in 𝓝 0, e (l t) = (t, 0) :=
      hprod.eventually (e.eventually_right_inverse htarg)
    filter_upwards [hright, ht.eventually hcoord, ht.eventually hnear] with t ht' hm hmem
    refine ⟨(hFst (l t)).symm.trans (congrArg Prod.fst ht'), ?_⟩
    have hP : P (l t) = c := e.injOn hm.1 he (by rw [hm.2, ht', he0])
    calc
      R (L t) = a.val.symm (P (l t)) := (a.val.left_inv hmem).symm
      _ = x := by rw [hP, hax]
  · rintro _ ⟨z, hz, rfl⟩ hr
    have hz' := hWs hz
    have hP : P z = c := congrArg a.val hr
    have hSnd : (e z).2 = 0 := by
      have h := congrArg Prod.snd hz'.2.2.2
      rw [hP, he0] at h
      exact h.symm
    have hEz : e z = (Z (a.val.symm z), 0) := Prod.ext (hFst z) hSnd
    change a.val.symm (e.symm (Z (a.val.symm z), 0)) = a.val.symm z
    rw [← hEz, e.left_inv hz'.2.1]

/-- The local section through a point of the zero fiber of a holomorphic
submersion with a holomorphic retraction, stated in the given atlas. -/
theorem exists_holomorphic_local_section_of_retraction (hRc : Continuous R)
    (hZ : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hR : ∀ (e q : Chart n X) z, z ∈ e.val.target → R (e.val.symm z) ∈ q.val.source →
      ContDiffAt ℂ ω (q.val ∘ R ∘ e.val.symm) z)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Surjective (fderiv ℂ (Z ∘ e.val.symm) z))
    (hzero : ∀ y, Z (R y) = 0) (hfix : ∀ y, Z y = 0 → R y = y) (hx : Z x = 0) :
    ∃ (U : Set X) (L : F → X), IsOpen U ∧ x ∈ U ∧ L 0 = x ∧ ContinuousAt L 0 ∧
      (∀ e : Chart n X, x ∈ e.val.source → ContDiffAt ℂ ω (e.val ∘ L) 0) ∧
      (∀ᶠ t in 𝓝 0, Z (L t) = t ∧ R (L t) = x) ∧
      ∀ y ∈ U, R y = x → L (Z y) = y := by
  let a := achart (Fin n → ℂ) x
  have ha : x ∈ a.val.source := mem_chart_source _ _
  have hc : a.val x ∈ a.val.target := a.val.map_source ha
  have h : R (a.val.symm (a.val x)) ∈ a.val.source := by
    rwa [a.val.left_inv ha, hfix x hx]
  exact exists_holomorphic_local_section_of_retraction_at a ha hRc.continuousAt
    (hZ a _ hc) (hR a a _ hc h) (hs a _ hc) (Eventually.of_forall hzero)
    (Eventually.of_forall hfix) hx

end KAWA
