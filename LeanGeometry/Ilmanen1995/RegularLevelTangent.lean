module

public import LeanGeometry.Ilmanen1995.RegularCutBoundary
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The oriented unit tangent of a regular material level

In a regular product chart the scalar defining the level is the first
coordinate. Positive surface transitions fixing that coordinate induce
positive transitions on the remaining coordinate. Normalizing the
immersed velocity gives the same unit tangent on overlaps.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff Manifold Topology

local notation "Plane" => ℝ × ℝ

/-- The derivative of a product transition that fixes the first coordinate
multiplies the level direction by its full determinant. -/
public theorem fderiv_apply_level_axis_eq_det {e : Plane → Plane}
    {z : Plane} (he : DifferentiableAt ℝ e z)
    (hFirst : Prod.fst ∘ e =ᶠ[𝓝 z] Prod.fst) :
    fderiv ℝ e z (0,1) = (0,(fderiv ℝ e z).toLinearMap.det) := by
  let B := Module.Basis.finTwoProd ℝ
  let L := (fderiv ℝ e z).toLinearMap
  have hF : (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ e z) =
      ContinuousLinearMap.fst ℝ ℝ ℝ := by
    rw [← fderiv.fst he]
    exact (hFirst.fderiv_eq (𝕜 := ℝ)).trans fderiv_fst
  have hF' (v : Plane) : (L v).1 = v.1 := DFunLike.congr_fun hF v
  have hDet : LinearMap.det L = (L (0,1)).2 := by
    rw [← LinearMap.det_toMatrix B L, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr, B, Matrix.cons_val_zero,
      Matrix.cons_val_one, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one, hF',
      one_mul, zero_mul, sub_zero]
  exact Prod.ext (hF' _) hDet.symm

/-- A positive, first-coordinate-preserving product transition is
orientation preserving in the induced one-dimensional coordinates. -/
public theorem deriv_regular_product_slice_pos {e : Plane → Plane}
    {r s : ℝ} (he : DifferentiableAt ℝ e (r,s))
    (hFirst : Prod.fst ∘ e =ᶠ[𝓝 (r,s)] Prod.fst)
    (hPos : 0 < (fderiv ℝ e (r,s)).toLinearMap.det) :
    0 < deriv (fun t ↦ (e (r,t)).2) s := by
  have hp : HasDerivAt (fun t : ℝ ↦ (r,t)) (0,1) s := by
    simpa using (hasDerivAt_const s r).prodMk (hasDerivAt_id s)
  have hSnd : HasFDerivAt (@Prod.snd ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (e (r,s)) :=
    hasFDerivAt_snd
  have hMain : HasDerivAt (fun t ↦ e (r,t)) (fderiv ℝ e (r,s) (0,1)) s :=
    he.hasFDerivAt.comp_hasDerivAt s hp
  have hd : deriv (fun t ↦ (e (r,t)).2) s = (fderiv ℝ e (r,s) (0,1)).2 :=
    (HasFDerivAt.comp_hasDerivAt (f := fun t ↦ e (r,t)) s hSnd hMain).deriv
  rw [hd, fderiv_apply_level_axis_eq_det he hFirst]
  exact hPos

/-- The genuine level transitions of two oriented regular product charts
have strictly positive derivative. Neither map must have any regularity
outside its indicated open domain. -/
public theorem deriv_level_transition_pos_of_product_charts {M : Type*} [TopologicalSpace M]
    {P : Set M} {r : ℝ}
    (a b : OpenPartialHomeomorph M Plane) (c d : OpenPartialHomeomorph P ℝ)
    (hcT : c.target = {s | (r,s) ∈ a.target})
    (hcI : ∀ s ∈ c.target, (c.symm s).val = a.symm (r,s))
    (hdS : d.source = Subtype.val ⁻¹' b.source)
    (hdF : ∀ y ∈ d.source, d y = (b y.val).2)
    {f : M → ℝ} (ha : EqOn (Prod.fst ∘ a) f a.source)
    (hb : EqOn (Prod.fst ∘ b) f b.source)
    {s : ℝ} (hs : s ∈ (c.symm.trans d).source)
    (he : DifferentiableAt ℝ (a.symm.trans b) (r,s))
    (hPos : 0 < (fderiv ℝ (a.symm.trans b) (r,s)).toLinearMap.det) :
    0 < deriv (c.symm.trans d) s := by
  let e := a.symm.trans b
  have hChart : ∀ u ∈ (c.symm.trans d).source, (r,u) ∈ e.source := by
    intro u hu
    change u ∈ c.target ∧ c.symm u ∈ d.source at hu
    have hT : (r,u) ∈ a.target := by simpa only [hcT, mem_ofPred_eq] using hu.1
    have hS : a.symm (r,u) ∈ b.source := by
      have h : c.symm u ∈ d.source := hu.2
      rw [hdS] at h
      change (c.symm u).val ∈ b.source at h
      rwa [hcI u hu.1] at h
    exact ⟨hT,hS⟩
  have hEq : (c.symm.trans d : ℝ → ℝ) =ᶠ[𝓝 s] (fun t ↦ (e (r,t)).2) :=
    ((c.symm.trans d).open_source.eventually_mem hs).mono fun u hu ↦ by
      change u ∈ c.target ∧ c.symm u ∈ d.source at hu
      change d (c.symm u) = (b (a.symm (r,u))).2
      rw [hdF _ hu.2, hcI _ hu.1]
  have hF : Prod.fst ∘ e =ᶠ[𝓝 (r,s)] Prod.fst :=
    (e.open_source.eventually_mem (hChart s hs)).mono fun z hz ↦
      (hb hz.2).trans ((ha (a.map_target hz.1)).symm.trans
        (congrArg Prod.fst (a.right_inv hz.1)))
  rw [hEq.deriv_eq]
  exact deriv_regular_product_slice_pos he hF hPos


local notation "IR" => 𝓘(ℝ, ℝ)

variable {L E : Type*} [TopologicalSpace L] [ChartedSpace ℝ L] [IsManifold IR ∞ L]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]


/-- A smooth immersed one-dimensional manifold with positive chart
transitions has a smooth oriented unit tangent field for its induced
metric. Its coordinate coefficient is the inverse of the immersed speed. -/
public theorem exists_oriented_unit_tangent_field (G : L → E) (hG : ContMDiff IR 𝓘(ℝ, E) ∞ G)
    (hSpeed : ∀ c ∈ atlas ℝ L, ∀ s ∈ c.target, deriv (G ∘ c.symm) s ≠ 0)
    (hPos : ∀ c ∈ atlas ℝ L, ∀ d ∈ atlas ℝ L,
      ∀ s ∈ (c.symm.trans d).source, 0 < deriv (c.symm.trans d) s) :
    ∃ V : ∀ p : L, TangentSpace IR p,
      ContMDiff IR (IR).tangent ∞ (fun p ↦ (⟨p,V p⟩ : TangentBundle IR L)) ∧
      (∀ p, V p ≠ 0) ∧ (∀ p, (@norm E inferInstance (mfderiv IR 𝓘(ℝ, E) G p (V p))) = 1) ∧
      (∀ c ∈ atlas ℝ L, ∀ p ∈ c.source,
        mfderiv IR IR c p (V p) = ‖deriv (G ∘ c.symm) (c p)‖⁻¹) := by
  let sp (c : OpenPartialHomeomorph L ℝ) (s : ℝ) := ‖deriv (G ∘ c.symm) s‖⁻¹
  let T (c : OpenPartialHomeomorph L ℝ) (p : L) : TangentSpace IR p :=
    mfderiv IR IR c.symm (c p) (sp c (c p))
  let V (p : L) : TangentSpace IR p := T (chartAt ℝ p) p
  have hcInv (c : OpenPartialHomeomorph L ℝ) (hc : c ∈ atlas ℝ L) :
      ContMDiffOn IR IR ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hcFwd (c : OpenPartialHomeomorph L ℝ) (hc : c ∈ atlas ℝ L) :
      ContMDiffOn IR IR ∞ c c.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hGchart (c : OpenPartialHomeomorph L ℝ) (hc : c ∈ atlas ℝ L) :
      ContDiffOn ℝ ∞ (G ∘ c.symm) c.target := (hG.comp_contMDiffOn (hcInv c hc)).contDiffOn
  have hD (c : OpenPartialHomeomorph L ℝ) (hc : c ∈ atlas ℝ L) (p : L) (hp : p ∈ c.source) :
      fderiv ℝ (G ∘ c.symm) (c p) = (mfderiv IR 𝓘(ℝ, E) G p).comp (mfderiv IR IR c.symm (c p)) := by
    have h := mfderiv_comp (c p) (hG.mdifferentiable (by simp) _)
      (((hcInv c hc _ (c.map_source hp)).contMDiffAt
        (c.open_target.mem_nhds (c.map_source hp))).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, c.left_inv hp] at h
    exact h
  have hInj (p : L) : Injective (mfderiv IR 𝓘(ℝ, E) G p) := by
    let c := chartAt ℝ p
    have hc : c ∈ atlas ℝ L := chart_mem_atlas ℝ p
    have hp : p ∈ c.source := mem_chart_source ℝ p
    have hGc : Injective (fderiv ℝ (G ∘ c.symm) (c p)) := by
      have h₁ : fderiv ℝ (G ∘ c.symm) (c p) 1 ≠ 0 := hSpeed c hc _ (c.map_source hp)
      intro a b hab
      have hs : (a-b) • fderiv ℝ (G ∘ c.symm) (c p) 1 = 0 := by
        rw [← map_smul, smul_eq_mul, mul_one, map_sub, hab, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right h₁)
    have hSurj : Surjective (mfderiv IR IR c.symm (c p)) := by
      exact ((mdifferentiable_of_mem_atlas hc).symm).mfderiv_surjective (c.map_source hp)
    rw [hD c hc p hp] at hGc
    intro v w hvw
    obtain ⟨a,rfl⟩ := hSurj v
    obtain ⟨b,rfl⟩ := hSurj w
    exact congrArg (mfderiv IR IR c.symm (c p)) (hGc hvw)
  have hPush (c : OpenPartialHomeomorph L ℝ) (hc : c ∈ atlas ℝ L) (p : L) (hp : p ∈ c.source) :
      mfderiv IR 𝓘(ℝ, E) G p (T c p) = NormedSpace.normalize (deriv (G ∘ c.symm) (c p)) := by
    change ((mfderiv IR 𝓘(ℝ, E) G p).comp (mfderiv IR IR c.symm (c p))) (sp c (c p)) = _
    rw [← hD c hc p hp]
    change fderiv ℝ (G ∘ c.symm) (c p) (sp c (c p)) =
      sp c (c p) • fderiv ℝ (G ∘ c.symm) (c p) 1
    rw [← map_smul, smul_eq_mul, mul_one]
  have hUnitOverlap (c d : OpenPartialHomeomorph L ℝ) (hc : c ∈ atlas ℝ L) (hd : d ∈ atlas ℝ L)
      (p : L) (hp : p ∈ c.source) (hp' : p ∈ d.source) : T c p = T d p := by
    apply hInj p
    rw [hPush c hc p hp, hPush d hd p hp']
    let φ := c.symm.trans d
    have hφz : c p ∈ φ.source := by
      change c p ∈ c.target ∧ c.symm (c p) ∈ d.source
      exact ⟨c.map_source hp, by rwa [c.left_inv hp]⟩
    have hφp : φ (c p) = d p := by rw [OpenPartialHomeomorph.trans_apply, c.left_inv hp]
    have hφDiff : DifferentiableAt ℝ φ (c p) := by
      have h₁ := (hcInv c hc _ (c.map_source hp)).contMDiffAt (c.open_target.mem_nhds (c.map_source hp))
      have h₂ := (hcFwd d hd p hp').contMDiffAt (d.open_source.mem_nhds hp')
      have h₂' : ContMDiffAt IR IR ∞ d (c.symm (c p)) := by rwa [c.left_inv hp]
      exact ((h₂'.comp (c p) h₁).contDiffAt).differentiableAt (by simp)
    have hdDiff := (hGchart d hd).differentiableOn (by simp) (d p) (d.map_source hp') |>.differentiableAt
      (d.open_target.mem_nhds (d.map_source hp'))
    have hEq : G ∘ c.symm =ᶠ[𝓝 (c p)] (G ∘ d.symm) ∘ φ :=
      (φ.open_source.eventually_mem hφz).mono fun z hz ↦ by
        change G (c.symm z) = G (d.symm (d (c.symm z)))
        have hzd : c.symm z ∈ d.source := hz.2
        rw [d.left_inv hzd]
    have hChain : deriv (G ∘ c.symm) (c p) =
        deriv φ (c p) • deriv (G ∘ d.symm) (d p) := by
      have hh := hdDiff.hasDerivAt
      rw [← hφp] at hh
      have hcomp := (hh.scomp (c p) hφDiff.hasDerivAt).deriv
      rw [hEq.deriv_eq, hcomp, hφp]
    rw [hChain, NormedSpace.normalize_smul_of_pos (hPos c hc d hd _ hφz)]
  have hLocal (c : OpenPartialHomeomorph L ℝ) (hc : c ∈ atlas ℝ L) (p : L) (hp : p ∈ c.source) :
      V p = T c p := hUnitOverlap _ _ (chart_mem_atlas ℝ p) hc _ (mem_chart_source ℝ p) hp
  have hSmooth : ContMDiff IR (IR).tangent ∞ (fun p ↦ (⟨p,V p⟩ : TangentBundle IR L)) := by
    intro p
    let c := chartAt ℝ p
    have hc : c ∈ atlas ℝ L := chart_mem_atlas ℝ p
    have hp : p ∈ c.source := mem_chart_source ℝ p
    have hz : c p ∈ c.target := c.map_source hp
    have hSp : ContDiffOn ℝ ∞ (sp c) c.target := by
      have hd := (hGchart c hc).deriv_of_isOpen c.open_target (show ∞ + 1 ≤ ∞ by simp)
      exact (hd.norm ℝ (hSpeed c hc)).inv (fun z hz' ↦ norm_ne_zero_iff.mpr (hSpeed c hc z hz'))
    let η (s : ℝ) : TangentBundle IR ℝ := ⟨s,sp c s⟩
    have hη : ContMDiffAt IR (IR).tangent ∞ η (c p) := by
      have hPair : ContMDiffAt IR ((IR).prod IR) ∞ (fun s : ℝ ↦ (s,sp c s)) (c p) :=
        contMDiffAt_id.prodMk (((hSp _ hz).contDiffAt (c.open_target.mem_nhds hz)).contMDiffAt)
      rw [chartedSpaceSelf_prod] at hPair
      exact ((contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := IR)).contMDiffAt.comp (c p) hPair)
    have hTc : ContMDiffAt (IR).tangent (IR).tangent ∞ (tangentMap IR IR c.symm) (η (c p)) :=
      ((hcInv c hc _ hz).contMDiffAt (c.open_target.mem_nhds hz)).contMDiffAt_tangentMap (by simp)
    have hC := (hcFwd c hc _ hp).contMDiffAt (c.open_source.mem_nhds hp)
    have hComp := (hTc.comp (c p) hη).comp p hC
    apply hComp.congr_of_eventuallyEq
    filter_upwards [c.open_source.eventually_mem hp] with q hq
    change (⟨q,V q⟩ : TangentBundle IR L) = ⟨c.symm (c q),T c q⟩
    rw [c.left_inv hq, hLocal c hc q hq]
  have hUnit (p : L) : (@norm E inferInstance (mfderiv IR 𝓘(ℝ, E) G p (V p))) = 1 := by
    change (@norm E inferInstance (mfderiv IR 𝓘(ℝ, E) G p (T (chartAt ℝ p) p))) = 1
    rw [hPush _ (chart_mem_atlas ℝ p) p (mem_chart_source ℝ p)]
    exact NormedSpace.norm_normalize (hSpeed _ (chart_mem_atlas ℝ p) _ ((chartAt ℝ p).map_source
      (mem_chart_source ℝ p)))
  refine ⟨V,hSmooth,?_,hUnit,?_⟩
  · intro p h
    have hh := hUnit p
    rw [h,map_zero] at hh
    change @norm E inferInstance (0 : E) = 1 at hh
    rw [norm_zero] at hh
    exact zero_ne_one hh
  · intro c hc p hp
    rw [hLocal c hc p hp]
    change ((mfderiv IR IR c p).comp (mfderiv IR IR c.symm (c p))) (sp c (c p)) = sp c (c p)
    have hC : c.MDifferentiable IR IR := mdifferentiable_of_mem_atlas hc
    have h := hC.comp_symm_deriv (c.map_source hp)
    rw [c.left_inv hp] at h
    exact DFunLike.congr_fun h (sp c (c p))


/-- A regular material level equipped with positive ambient product charts
inherits a smooth unit tangent in its induced metric. Smoothness and
nonvanishing of the slice speeds follow from the ambient immersion. -/
public theorem exists_oriented_regular_level_unit_tangent_field
    {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold 𝓘(ℝ, Plane) ∞ M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : Set M} {f : M → ℝ} {r : ℝ}
    [ChartedSpace ℝ {x ∈ u | f x = r}] [IsManifold IR ∞ {x ∈ u | f x = r}]
    (F : M → E) (hF : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, E) ∞ F)
    (hImm : ∀ x ∈ u, Injective (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, E) F x))
    (hIncl : ContMDiff IR 𝓘(ℝ, Plane) ∞ (Subtype.val : {x ∈ u | f x = r} → M))
    (a : OpenPartialHomeomorph {x ∈ u | f x = r} ℝ → OpenPartialHomeomorph M Plane)
    (ha : ∀ c ∈ atlas ℝ {x ∈ u | f x = r},
      c.source = Subtype.val ⁻¹' (a c).source ∧
        c.target = {s | (r,s) ∈ (a c).target} ∧ (a c).source ⊆ u ∧
        ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ (a c) (a c).source ∧
        ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ (a c).symm (a c).target ∧
        EqOn (Prod.fst ∘ a c) f (a c).source ∧
        (∀ p ∈ c.source, c p = (a c p.val).2) ∧
        ∀ s ∈ c.target, (c.symm s).val = (a c).symm (r,s))
    (hPos : ∀ c ∈ atlas ℝ {x ∈ u | f x = r}, ∀ d ∈ atlas ℝ {x ∈ u | f x = r},
      ∀ z ∈ ((a c).symm.trans (a d)).source,
        0 < (fderiv ℝ ((a c).symm.trans (a d)) z).toLinearMap.det) :
    let G (p : {x ∈ u | f x = r}) := F p.val
    ∃ V : ∀ p : {x ∈ u | f x = r}, TangentSpace IR p,
      ContMDiff IR (IR).tangent ∞ (fun p ↦ (⟨p,V p⟩ : TangentBundle IR {x ∈ u | f x = r})) ∧
      (∀ p, V p ≠ 0) ∧ (∀ p, (@norm E inferInstance (mfderiv IR 𝓘(ℝ, E) G p (V p))) = 1) ∧
      (∀ c ∈ atlas ℝ {x ∈ u | f x = r}, ∀ p ∈ c.source,
        mfderiv IR IR c p (V p) = ‖deriv (G ∘ c.symm) (c p)‖⁻¹) := by
  intro G
  have hG : ContMDiff IR 𝓘(ℝ, E) ∞ G := hF.comp hIncl
  apply exists_oriented_unit_tangent_field G hG
  · intro c hc s hs
    obtain ⟨_,hTar,hSu,hDif,hDifInv,_,_,hInv⟩ := ha c hc
    have hZ : (r,s) ∈ (a c).target := by simpa only [hTar, mem_ofPred_eq] using hs
    have hM : (a c).symm (r,s) ∈ (a c).source := (a c).map_target hZ
    have hDi : (a c).MDifferentiable 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) :=
      ⟨hDif.mdifferentiableOn (by simp),hDifInv.mdifferentiableOn (by simp)⟩
    have hED : DifferentiableAt ℝ (F ∘ (a c).symm) (r,s) :=
      ((hF.comp_contMDiffOn hDifInv _ hZ).contMDiffAt ((a c).open_target.mem_nhds hZ)
        |>.contDiffAt).differentiableAt (by simp)
    have hComp : fderiv ℝ (F ∘ (a c).symm) (r,s) =
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, E) F ((a c).symm (r,s))).comp
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (a c).symm (r,s)) := by
      have h := mfderiv_comp (r,s) (hF.mdifferentiable (by simp) _)
        (hDi.mdifferentiableAt_symm hZ)
      rw [mfderiv_eq_fderiv] at h
      exact h
    have hJ : Injective (fderiv ℝ (F ∘ (a c).symm) (r,s)) := by
      rw [hComp]
      exact (hImm _ (hSu hM)).comp (hDi.symm.mfderiv_injective hZ)
    have heq : G ∘ c.symm =ᶠ[𝓝 s] (fun t ↦ (F ∘ (a c).symm) (r,t)) :=
      (c.open_target.eventually_mem hs).mono fun t ht ↦ congrArg F (hInv t ht)
    rw [heq.deriv_eq]
    exact deriv_regular_level_curve_ne_zero hED hJ
  · intro c hc d hd s hs
    obtain ⟨_,hTar,_,_,hDiInv,hFirst,_,hInv⟩ := ha c hc
    obtain ⟨hSrc,_,_,hD,_,hFirst',hFor,_⟩ := ha d hd
    have hMem : (r,s) ∈ ((a c).symm.trans (a d)).source := by
      change s ∈ c.target ∧ c.symm s ∈ d.source at hs
      have hT : (r,s) ∈ (a c).target := by simpa only [hTar, mem_ofPred_eq] using hs.1
      have hS : c.symm s ∈ d.source := hs.2
      rw [hSrc] at hS
      change (c.symm s).val ∈ (a d).source at hS
      rw [hInv s hs.1] at hS
      exact ⟨hT,hS⟩
    have hDiff : DifferentiableAt ℝ ((a c).symm.trans (a d)) (r,s) := by
      have h₁ := (hDiInv _ hMem.1).contMDiffAt ((a c).open_target.mem_nhds hMem.1)
      have h₂ := (hD _ hMem.2).contMDiffAt ((a d).open_source.mem_nhds hMem.2)
      exact ((h₂.comp (r,s) h₁).contDiffAt).differentiableAt (by simp)
    exact deriv_level_transition_pos_of_product_charts _ _ _ _ hTar hInv hSrc hFor
      hFirst hFirst' hs hDiff (hPos _ hc _ hd _ hMem)

end LeanGeometry.Ilmanen1995
