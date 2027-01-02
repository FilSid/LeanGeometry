module

public import LeanGeometry.Ilmanen1995.CompactSurfaceGenus
public import LeanGeometry.Ilmanen1995.SmoothCircleDiskExtension
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.MayerVietoris
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Finrank
public import TauCeti.Geometry.Manifold.Gluing.GlueData
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.Morse.CWModel
public import TauCeti.Geometry.Manifold.Morse.Deformation.Normalized
public import TauCeti.Geometry.Manifold.Morse.EulerCharacteristic
public import TauCeti.Geometry.Manifold.Riemannian.Poisson
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Chart
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Isometry
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
public import TauCeti.Topology.Category.TopCat.GlueData

/-! # Smooth Riemannian disk recognition

Let `U` be an open subset of a boundaryless smooth 2-manifold `M` containing a compact
connected region `SigmaBar ⊆ U` of mod-2 Euler characteristic `1`, together with a
smooth open collar embedding `ψ : {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < 9 / 4} → U` covering
`U \ SigmaBar` with `SigmaBar ∩ range ψ = ψ '' {1 < ‖w‖ ≤ 3 / 2}` and leaving every compact
subset of `U` as `‖w‖ → (9 / 4)⁻`.

This file begins with Section 1: constructing the reflection double `doubleSpace` of `U`
along the collar annulus via the smooth anti-conformal involution
`w ↦ (9 / 4 : ℂ) / conj w` fixing `{‖w‖ = 3 / 2}`, and proving that it is a compact,
connected, Hausdorff, second-countable smooth 2-manifold.
-/

@[expose] public section

namespace LeanGeometry.Ilmanen1995

open Set Function Filter Topology Metric CategoryTheory TopologicalSpace Module
open scoped Manifold ContDiff RealInnerProductSpace ComplexConjugate

universe u

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)

/-! ## Section 1: The reflection double of a collared open subsurface -/

section CollarDouble

/-- The open collar annulus `{w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < 9 / 4}`. -/
def collarAnnulus : Set ℂ :=
  {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < 9 / 4}

/-- The smooth anti-conformal reflection `w ↦ (9 / 4) / conj w` on `ℂ`, preserving
`collarAnnulus` and fixing the circle `{‖w‖ = 3 / 2}`. -/
noncomputable def collarReflect (w : ℂ) : ℂ :=
  ((9 / 4 : ℝ) : ℂ) / starRingEnd ℂ w

theorem isOpen_collarAnnulus : IsOpen collarAnnulus :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

theorem collarReflect_ne_zero {w : ℂ} (hw : w ≠ 0) : collarReflect w ≠ 0 :=
  div_ne_zero (by norm_num) ((map_ne_zero _).mpr hw)

theorem norm_collarReflect (w : ℂ) : ‖collarReflect w‖ = (9 / 4 : ℝ) / ‖w‖ := by
  simp [collarReflect]

theorem collarReflect_mapsTo : MapsTo collarReflect collarAnnulus collarAnnulus := by
  intro w ⟨h1, h2⟩
  have hwpos : 0 < ‖w‖ := by linarith
  refine ⟨?_, ?_⟩
  · rw [norm_collarReflect, one_lt_div hwpos]; exact h2
  · rw [norm_collarReflect, div_lt_iff₀ hwpos]; linarith

theorem collarReflect_involutive {w : ℂ} : collarReflect (collarReflect w) = w := by
  by_cases hw : w = 0
  · simp [collarReflect, hw]
  · simp only [collarReflect, map_div₀, RingHomCompTriple.comp_apply,
      RingHom.id_apply, Complex.conj_ofReal]
    have hnum : ((9 / 4 : ℝ) : ℂ) ≠ 0 := by norm_num
    field_simp [hnum, hw]

theorem collarReflect_eq_self_iff {w : ℂ} (hw : w ∈ collarAnnulus) :
    collarReflect w = w ↔ ‖w‖ = 3 / 2 := by
  have hwpos : 0 < ‖w‖ := by linarith [hw.1]
  have hwne : w ≠ 0 := norm_pos_iff.mp hwpos
  have hcne : starRingEnd ℂ w ≠ 0 := (map_ne_zero _).mpr hwne
  constructor
  · intro heq
    have hn := congrArg norm heq
    rw [norm_collarReflect] at hn
    have hsq : ‖w‖ ^ 2 = (3 / 2 : ℝ) ^ 2 := by
      have : (9 / 4 : ℝ) = ‖w‖ * ‖w‖ := (div_eq_iff hwpos.ne').mp hn
      linarith
    nlinarith
  · intro hn
    have hnsq : w * starRingEnd ℂ w = ((9 / 4 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
      push_cast; norm_num
    exact (div_eq_iff hcne).mpr hnsq.symm

theorem contDiffOn_collarReflect : ContDiffOn ℝ ∞ collarReflect collarAnnulus := by
  intro w hw
  have hwne : w ≠ 0 := norm_pos_iff.mp (by linarith [hw.1])
  have hcne : starRingEnd ℂ w ≠ 0 := (map_ne_zero _).mpr hwne
  have hconj : ContDiffAt ℝ ∞ (fun z : ℂ ↦ starRingEnd ℂ z) w :=
    Complex.conjCLE.contDiff.contDiffAt
  have hinv : ContDiffAt ℝ ∞ (fun z : ℂ ↦ (starRingEnd ℂ z)⁻¹) w :=
    ((contDiffAt_inv (𝕜 := ℂ) hcne).restrict_scalars ℝ).comp w hconj
  have hmul : ContDiffAt ℝ ∞ (fun z : ℂ ↦ ((9 / 4 : ℝ) : ℂ) * (starRingEnd ℂ z)⁻¹) w :=
    contDiffAt_const.mul hinv
  have heq : collarReflect = fun z : ℂ ↦ ((9 / 4 : ℝ) : ℂ) * (starRingEnd ℂ z)⁻¹ :=
    funext fun z ↦ by simp [collarReflect, div_eq_mul_inv]
  rw [heq]
  exact hmul.contDiffWithinAt

/-- Data for a compact connected region `SigmaBar` inside an open subset `U` of a
smooth boundaryless 2-manifold `M`, with an explicit smooth open collar embedding
`ψ : collarAnnulus → U`. -/
structure CollaredRegion (M : Type u) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace Plane M] [IsManifold IP ∞ M] where
  U : Set M
  SigmaBar : Set M
  hU_open : IsOpen U
  hSigma_compact : IsCompact SigmaBar
  hSigma_conn : IsConnected SigmaBar
  hSigma_sub : SigmaBar ⊆ U
  ψ : ℂ → M
  hψ_maps : MapsTo ψ collarAnnulus U
  hψ_emb : IsOpenEmbedding (fun w : ↥collarAnnulus ↦ (⟨ψ w.val, hψ_maps w.2⟩ : ↥U))
  hψ_smooth : ContMDiffOn IC IP ∞ ψ collarAnnulus
  ψ_inv : M → ℂ
  hψ_left : ∀ w ∈ collarAnnulus, ψ_inv (ψ w) = w
  hψ_right : ∀ x ∈ ψ '' collarAnnulus, ψ (ψ_inv x) = x
  hψ_inv_smooth : ContMDiffOn IP IC ∞ ψ_inv (ψ '' collarAnnulus)
  hψ_cover : U = SigmaBar ∪ ψ '' collarAnnulus
  hψ_inter : SigmaBar ∩ ψ '' collarAnnulus = ψ '' {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ ≤ 3 / 2}
  hψ_proper : ∀ K : Set M, IsCompact K → K ⊆ U →
    ∃ R : ℝ, R < 9 / 4 ∧ ∀ w : ℂ, R ≤ ‖w‖ → ‖w‖ < 9 / 4 → ψ w ∉ K

namespace CollaredRegion

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [IsManifold IP ∞ M] (C : CollaredRegion.{u} M)

/-- The open subset `C.U` viewed as a `TopologicalSpace.Opens M`. -/
def uOpen : Opens M := ⟨C.U, C.hU_open⟩

/-- The collar image inside `↥C.U`, as an open subset of `↥C.U`. -/
def collarOpen : Opens ↥C.U :=
  ⟨range (fun w : ↥collarAnnulus ↦ (⟨C.ψ w.val, C.hψ_maps w.2⟩ : ↥C.U)),
   C.hψ_emb.isOpen_range⟩

theorem mem_collarOpen_iff (x : ↥C.U) :
    x ∈ C.collarOpen ↔ ∃ w ∈ collarAnnulus, C.ψ w = x.val := by
  constructor
  · rintro ⟨⟨w, hw⟩, hx⟩
    exact ⟨w, hw, congrArg Subtype.val hx⟩
  · rintro ⟨w, hw, hx⟩
    exact ⟨⟨w, hw⟩, Subtype.ext hx⟩

/-- The smooth reflection involution on `↥C.collarOpen`, obtained by conjugating
`collarReflect` by `C.ψ`. -/
noncomputable def collarInvolution (x : ↥C.collarOpen) : ↥C.collarOpen :=
  let hw_ex : ∃ w : ↥collarAnnulus, (⟨C.ψ w.val, C.hψ_maps w.2⟩ : ↥C.U) = x.1 := x.2
  let w : ↥collarAnnulus := Classical.choose hw_ex
  ⟨⟨C.ψ (collarReflect w.val), C.hψ_maps (collarReflect_mapsTo w.2)⟩,
   ⟨⟨collarReflect w.val, collarReflect_mapsTo w.2⟩, rfl⟩⟩

theorem collarInvolution_apply_ψ {w : ℂ} (hw : w ∈ collarAnnulus) :
    C.collarInvolution ⟨⟨C.ψ w, C.hψ_maps hw⟩, ⟨⟨w, hw⟩, rfl⟩⟩ =
      ⟨⟨C.ψ (collarReflect w), C.hψ_maps (collarReflect_mapsTo hw)⟩,
       ⟨⟨collarReflect w, collarReflect_mapsTo hw⟩, rfl⟩⟩ := by
  apply Subtype.ext; apply Subtype.ext
  let hw_ex : ∃ a : ↥collarAnnulus, (⟨C.ψ a.val, C.hψ_maps a.2⟩ : ↥C.U) = ⟨C.ψ w, C.hψ_maps hw⟩ :=
    ⟨⟨w, hw⟩, rfl⟩
  have heq : Classical.choose hw_ex = ⟨w, hw⟩ :=
    C.hψ_emb.injective (Classical.choose_spec hw_ex)
  change C.ψ (collarReflect (Classical.choose hw_ex).val) = C.ψ (collarReflect w)
  rw [heq]

theorem collarInvolution_involutive : Involutive C.collarInvolution := by
  intro x
  obtain ⟨⟨w, hw⟩, hwx⟩ := x.2
  have hx : x = ⟨⟨C.ψ w, C.hψ_maps hw⟩, ⟨⟨w, hw⟩, rfl⟩⟩ :=
    Subtype.ext hwx.symm
  rw [hx, C.collarInvolution_apply_ψ hw, C.collarInvolution_apply_ψ (collarReflect_mapsTo hw)]
  apply Subtype.ext; apply Subtype.ext
  exact congrArg C.ψ collarReflect_involutive

/-- The smooth reflection `collarInvolution` is continuous on `↥C.collarOpen`. -/
theorem continuous_collarInvolution : Continuous C.collarInvolution := by
  have hρ : Continuous (fun w : ↥collarAnnulus ↦
      (⟨collarReflect w.val, collarReflect_mapsTo w.2⟩ : ↥collarAnnulus)) :=
    ((contDiffOn_collarReflect.continuousOn).comp_continuous
      continuous_subtype_val (fun w ↦ w.2)).subtype_mk _
  let e : ↥collarAnnulus ≃ₜ ↥C.collarOpen :=
    (Homeomorph.Set.univ ↥collarAnnulus).symm.trans
      ((C.hψ_emb.toIsEmbedding.homeomorphImage (univ : Set ↥collarAnnulus)).trans
        (Homeomorph.setCongr image_univ))
  have hfact : C.collarInvolution = fun x ↦ e ⟨collarReflect (e.symm x).val,
      collarReflect_mapsTo (e.symm x).2⟩ := by
    funext x
    obtain ⟨w, rfl⟩ := e.surjective x
    rw [e.symm_apply_apply]
    change C.collarInvolution ⟨⟨C.ψ w.val, C.hψ_maps w.2⟩, ⟨w, rfl⟩⟩ = _
    rw [C.collarInvolution_apply_ψ w.2]
    rfl
  rw [hfact]
  exact e.continuous.comp (hρ.comp e.symm.continuous)

/-- For any `s ∈ (1, 9 / 4)`, the closed outer collar `{s ≤ ‖w‖ < 9 / 4}` has
closed image in `↥C.U`. -/
theorem isClosed_outerCollar {s : ℝ} (hs1 : 1 < s) (hs2 : s < 9 / 4) :
    IsClosed {x : ↥C.U | ∃ w ∈ collarAnnulus, s ≤ ‖w‖ ∧ C.ψ w = x.val} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Plane M
  obtain ⟨K, hK_nhds, hK_sub_U, hK_comp⟩ :=
    local_compact_nhds (C.hU_open.mem_nhds x.2)
  obtain ⟨R₁, hR₁lt, hR₁out⟩ := C.hψ_proper K hK_comp hK_sub_U
  let R₂ : ℝ := max s R₁
  let A_comp : Set ℂ := {w : ℂ | s ≤ ‖w‖ ∧ ‖w‖ ≤ R₂}
  have hA_sub : A_comp ⊆ collarAnnulus := fun w ⟨h1, h2⟩ ↦
    ⟨lt_of_lt_of_le hs1 h1, lt_of_le_of_lt h2 (max_lt hs2 hR₁lt)⟩
  have hA_comp : IsCompact A_comp := by
    have hcl : IsClosed A_comp :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    have hbd : A_comp ⊆ closedBall (0 : ℂ) R₂ := fun w hw ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw.2
    exact (isCompact_closedBall (0 : ℂ) R₂).of_isClosed_subset hcl hbd
  have hψA_comp : IsCompact (Subtype.val ⁻¹' (C.ψ '' A_comp) : Set ↥C.U) := by
    let incl : ↥A_comp → ↥collarAnnulus := fun w ↦ ⟨w.val, hA_sub w.2⟩
    have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
    have : CompactSpace ↥A_comp := isCompact_iff_compactSpace.mp hA_comp
    have hcomp_img : IsCompact (range (fun w : ↥A_comp ↦
        (⟨C.ψ w.val, C.hψ_maps (hA_sub w.2)⟩ : ↥C.U))) :=
      isCompact_range (C.hψ_emb.continuous.comp hincl)
    have heq : (Subtype.val ⁻¹' (C.ψ '' A_comp) : Set ↥C.U) =
        range (fun w : ↥A_comp ↦ (⟨C.ψ w.val, C.hψ_maps (hA_sub w.2)⟩ : ↥C.U)) := by
      ext y; constructor
      · rintro ⟨w, hw, hwy⟩; exact ⟨⟨w, hw⟩, Subtype.ext hwy⟩
      · rintro ⟨⟨w, hw⟩, hwy⟩; exact ⟨w, hw, congrArg Subtype.val hwy⟩
    rwa [heq]
  have hx_not : x ∉ (Subtype.val ⁻¹' (C.ψ '' A_comp) : Set ↥C.U) := by
    rintro ⟨w, hw, hwx⟩
    exact hx ⟨w, hA_sub hw, hw.1, hwx⟩
  have hW_nhds : (Subtype.val ⁻¹' K) ∩ (Subtype.val ⁻¹' (C.ψ '' A_comp))ᶜ ∈ 𝓝 x :=
    Filter.inter_mem (continuous_subtype_val.continuousAt.preimage_mem_nhds hK_nhds)
      (hψA_comp.isClosed.isOpen_compl.mem_nhds hx_not)
  refine Filter.mem_of_superset hW_nhds ?_
  rintro y ⟨hyK, hyA⟩ ⟨w, hw, hsw, hwy⟩
  by_cases hle : ‖w‖ ≤ R₂
  · exact hyA ⟨w, ⟨hsw, hle⟩, hwy⟩
  · have hR₁le : R₁ ≤ ‖w‖ := le_trans (le_max_right s R₁) (le_of_not_ge hle)
    exact hR₁out w hR₁le hw.2 (hwy ▸ hyK)

/-- The `Opens` defining the overlap `V (i, j)` of the reflection double. -/
def doubleVOpen (i j : ULift.{u} Bool) : Opens ↥C.U :=
  ⟨{x : ↥C.U | i = j ∨ x ∈ C.collarOpen}, by
    by_cases h : i = j
    · simp [h]
    · simpa [h] using C.collarOpen.isOpen⟩

/-- The `MkCore` gluing two copies of `↥C.U` along `C.collarOpen` via the smooth reflection
`C.collarInvolution`. -/
noncomputable def doubleGlueCore : TopCat.GlueData.MkCore.{u} where
  J := ULift.{u} Bool
  U := fun _ ↦ TopCat.of ↥C.U
  V := fun i j ↦ C.doubleVOpen i j
  t := fun i j ↦
    TopCat.ofHom ⟨fun x ↦
      if h : i = j then ⟨x.1, Or.inl h.symm⟩
      else
        have hx : x.1 ∈ C.collarOpen := x.2.resolve_left h
        ⟨(C.collarInvolution ⟨x.1, hx⟩).1, Or.inr (C.collarInvolution ⟨x.1, hx⟩).2⟩, by
      by_cases h : i = j
      · simp only [h, ↓reduceDIte]
        exact continuous_subtype_val.subtype_mk _
      · simp only [h, ↓reduceDIte]
        have hincl : Continuous (fun x : ↥(C.doubleVOpen i j) ↦
            (⟨x.1, x.2.resolve_left h⟩ : ↥C.collarOpen)) :=
          continuous_subtype_val.subtype_mk _
        exact (continuous_subtype_val.comp (C.continuous_collarInvolution.comp hincl)).subtype_mk _⟩
  V_id := fun _ ↦ eq_top_iff.2 fun _ _ ↦ Or.inl rfl
  t_id := fun _ ↦ by ext x; simp; rfl
  t_inter := fun i j k x hx ↦ by
    change j = k ∨ _ ∈ C.collarOpen
    by_cases hij : i = j
    · subst hij
      dsimp only [TopCat.hom_ofHom, ContinuousMap.coe_mk]
      simp only [↓reduceDIte]
      exact hx
    · have hxk : x.1 ∈ C.collarOpen := x.2.resolve_left hij
      dsimp only [TopCat.hom_ofHom, ContinuousMap.coe_mk]
      simp only [hij, ↓reduceDIte]
      exact Or.inr (C.collarInvolution ⟨x.1, hxk⟩).2
  cocycle := fun i j k x hx ↦ by
    ext
    rcases i with ⟨bi⟩; rcases j with ⟨bj⟩; rcases k with ⟨bk⟩
    cases bi <;> cases bj <;> cases bk
    · rfl
    · rfl
    · have hx' : x.1 ∈ C.collarOpen := x.2.resolve_left (by decide)
      dsimp only [TopCat.hom_ofHom, ContinuousMap.coe_mk]
      simp only [show (⟨false⟩ : ULift.{u} Bool) ≠ ⟨true⟩ by decide,
        show (⟨true⟩ : ULift.{u} Bool) ≠ ⟨false⟩ by decide, ↓reduceDIte]
      exact congrArg (fun a : ↥C.collarOpen ↦ a.1.1) (C.collarInvolution_involutive ⟨x.1, hx'⟩)
    · rfl
    · rfl
    · have hx' : x.1 ∈ C.collarOpen := x.2.resolve_left (by decide)
      dsimp only [TopCat.hom_ofHom, ContinuousMap.coe_mk]
      simp only [show (⟨false⟩ : ULift.{u} Bool) ≠ ⟨true⟩ by decide,
        show (⟨true⟩ : ULift.{u} Bool) ≠ ⟨false⟩ by decide, ↓reduceDIte]
      exact congrArg (fun a : ↥C.collarOpen ↦ a.1.1) (C.collarInvolution_involutive ⟨x.1, hx'⟩)
    · rfl
    · rfl

/-- The `TopCat.GlueData` gluing two copies of `↥C.U` along `C.collarOpen` via
the smooth reflection `C.collarInvolution`. -/
noncomputable def doubleGlueData : TopCat.GlueData.{u} :=
  TopCat.GlueData.mk' C.doubleGlueCore

theorem doubleGlueData_f_val (i j : ULift.{u} Bool) (z : ↥(C.doubleVOpen i j)) :
    (C.doubleGlueData.f i j z : ↥C.U) = z.1 := rfl

theorem doubleGlueData_t_val_eq (i : ULift.{u} Bool) (z : ↥(C.doubleVOpen i i)) :
    ((C.doubleGlueData.t i i z : ↥(C.doubleVOpen i i)).1 : ↥C.U) = z.1 := by
  dsimp only [doubleGlueData, TopCat.GlueData.mk', doubleGlueCore]
  simp
  rfl

theorem doubleGlueData_t_val_ne {i j : ULift.{u} Bool} (hij : i ≠ j)
    (z : ↥(C.doubleVOpen i j)) :
    ((C.doubleGlueData.t i j z : ↥(C.doubleVOpen j i)).1 : ↥C.U) =
      (C.collarInvolution ⟨z.1, z.2.resolve_left hij⟩).1 := by
  dsimp only [doubleGlueData, TopCat.GlueData.mk', doubleGlueCore]
  simp [hij]
  rfl

/-- The reflection double of `C.U` along the collar annulus. -/
abbrev doubleSpace : Type u := C.doubleGlueData.toGlueData.glued

/-- The `i`-th copy of `↥C.U` inside `C.doubleSpace`. -/
noncomputable def doubleι (i : Bool) (x : ↥C.U) : C.doubleSpace :=
  C.doubleGlueData.toGlueData.ι ⟨i⟩ x

/-- Compatibility of the reflection involution with the gluing relation. -/
theorem doubleι_collarReflect (i : Bool) {w : ℂ} (hw : w ∈ collarAnnulus) :
    C.doubleι i ⟨C.ψ w, C.hψ_maps hw⟩ =
      C.doubleι (!i) ⟨C.ψ (collarReflect w), C.hψ_maps (collarReflect_mapsTo hw)⟩ := by
  let x : ↥C.U := ⟨C.ψ w, C.hψ_maps hw⟩
  have hne : (⟨i⟩ : ULift.{u} Bool) ≠ ⟨!i⟩ := by cases i <;> decide
  have hxV : x ∈ C.doubleVOpen ⟨i⟩ ⟨!i⟩ := Or.inr ⟨⟨w, hw⟩, rfl⟩
  have hgl := C.doubleGlueData.glue_condition_apply ⟨i⟩ ⟨!i⟩ ⟨x, hxV⟩
  have hinv := congrArg (fun a : ↥C.collarOpen ↦ a.1) (C.collarInvolution_apply_ψ hw)
  have ht_eq : (C.doubleGlueData.f ⟨!i⟩ ⟨i⟩ (C.doubleGlueData.t ⟨i⟩ ⟨!i⟩ ⟨x, hxV⟩) : ↥C.U) =
      ⟨C.ψ (collarReflect w), C.hψ_maps (collarReflect_mapsTo hw)⟩ := by
    have hx_col : x ∈ C.collarOpen := ⟨⟨w, hw⟩, rfl⟩
    have h1 : (C.doubleGlueData.f ⟨!i⟩ ⟨i⟩ (C.doubleGlueData.t ⟨i⟩ ⟨!i⟩ ⟨x, hxV⟩) : ↥C.U) =
        (C.collarInvolution ⟨x, hx_col⟩).1 :=
      C.doubleGlueData_t_val_ne hne ⟨x, hxV⟩
    exact h1.trans hinv
  change C.doubleGlueData.toGlueData.ι ⟨i⟩ x =
    C.doubleGlueData.toGlueData.ι ⟨!i⟩ ⟨C.ψ (collarReflect w), C.hψ_maps (collarReflect_mapsTo hw)⟩
  calc C.doubleGlueData.toGlueData.ι ⟨i⟩ x
      = C.doubleGlueData.toGlueData.ι ⟨i⟩ (C.doubleGlueData.f ⟨i⟩ ⟨!i⟩ ⟨x, hxV⟩) := rfl
    _ = C.doubleGlueData.toGlueData.ι ⟨!i⟩
          (C.doubleGlueData.f ⟨!i⟩ ⟨i⟩ (C.doubleGlueData.t ⟨i⟩ ⟨!i⟩ ⟨x, hxV⟩)) := hgl.symm
    _ = C.doubleGlueData.toGlueData.ι ⟨!i⟩
          ⟨C.ψ (collarReflect w), C.hψ_maps (collarReflect_mapsTo hw)⟩ := by
        exact congrArg (C.doubleGlueData.toGlueData.ι ⟨!i⟩) ht_eq

/-- The smooth open-subspace chart atlas on `↥C.U`. -/
noncomputable instance instChartedSpaceU : ChartedSpace Plane ↥C.U :=
  C.uOpen.instChartedSpace

/-- Each piece of `C.doubleGlueData` carries the open-subspace smooth chart atlas of `↥C.U`. -/
noncomputable instance instChartedSpaceDoubleU (i : C.doubleGlueData.J) :
    ChartedSpace Plane (C.doubleGlueData.U i) :=
  C.instChartedSpaceU

/-- Each overlap of `C.doubleGlueData` carries the open-subspace smooth chart atlas. -/
noncomputable instance instChartedSpaceDoubleV (p : C.doubleGlueData.J × C.doubleGlueData.J) :
    ChartedSpace Plane (C.doubleGlueData.V p) :=
  (C.doubleVOpen p.1 p.2).instChartedSpace

/-- Each piece of `C.doubleGlueData` is a smooth 2-manifold. -/
instance instIsManifoldDoubleU (i : C.doubleGlueData.J) :
    IsManifold IP ∞ (C.doubleGlueData.U i) :=
  inferInstanceAs (IsManifold IP ∞ ↥C.uOpen)

/-- The smooth manifold atlas on `C.doubleSpace` from `TopCat.GlueData.chartedSpace`. -/
noncomputable instance instChartedSpaceDoubleSpace : ChartedSpace Plane C.doubleSpace :=
  C.doubleGlueData.chartedSpace Plane

/-- Helper: any point in `C.doubleSpace` lies in one of the two copies of `C.SigmaBar`. -/
private theorem mem_double_cover (p : C.doubleSpace) :
    p ∈ C.doubleι false '' (Subtype.val ⁻¹' C.SigmaBar) ∪
      C.doubleι true '' (Subtype.val ⁻¹' C.SigmaBar) := by
  obtain ⟨⟨i⟩, x, rfl⟩ := C.doubleGlueData.ι_jointly_surjective p
  by_cases hx : x.val ∈ C.SigmaBar
  · cases i
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩
  · have hmem : x.val ∈ C.ψ '' collarAnnulus := by
      have hxU : x.val ∈ C.SigmaBar ∪ C.ψ '' collarAnnulus := by rw [← C.hψ_cover]; exact x.2
      exact hxU.resolve_left hx
    obtain ⟨w, hw, hwx⟩ := hmem
    have hgt : 3 / 2 < ‖w‖ := by
      by_contra! hle
      have : x.val ∈ C.SigmaBar ∩ C.ψ '' collarAnnulus := by
        rw [C.hψ_inter]; exact ⟨w, ⟨hw.1, hle⟩, hwx⟩
      exact hx this.1
    have hρ_le : ‖collarReflect w‖ ≤ 3 / 2 := by
      rw [norm_collarReflect, div_le_iff₀ (by linarith [hw.1])]; linarith
    have hρ_mem : collarReflect w ∈ collarAnnulus := collarReflect_mapsTo hw
    have hρ_sig : C.ψ (collarReflect w) ∈ C.SigmaBar := by
      have : C.ψ (collarReflect w) ∈ C.SigmaBar ∩ C.ψ '' collarAnnulus := by
        rw [C.hψ_inter]; exact ⟨collarReflect w, ⟨hρ_mem.1, hρ_le⟩, rfl⟩
      exact this.1
    have hx_eq : x = ⟨C.ψ w, C.hψ_maps hw⟩ := Subtype.ext hwx.symm
    have hgl : C.doubleGlueData.toGlueData.ι ⟨i⟩ x =
        C.doubleι (!i) ⟨C.ψ (collarReflect w), C.hψ_maps hρ_mem⟩ := by
      change C.doubleι i x = _
      rw [hx_eq]; exact C.doubleι_collarReflect i hw
    cases i
    · exact Or.inr ⟨_, hρ_sig, hgl.symm⟩
    · exact Or.inl ⟨_, hρ_sig, hgl.symm⟩

/-- The gluing relation of `C.doubleGlueData` is closed, so `C.doubleSpace` is Hausdorff. -/
theorem t2Space_doubleSpace : T2Space C.doubleSpace := by
  classical
  have hT2U : T2Space ↥C.U := Topology.IsEmbedding.subtypeVal.t2Space
  refine C.doubleGlueData.t2Space_iff_isClosed_chartRel.2 fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    have hdiag : C.doubleGlueData.chartRel i i = diagonal ↥C.U := by
      ext ⟨x, y⟩
      rw [C.doubleGlueData.mem_chartRel_iff_exists]
      constructor
      · rintro ⟨z, hz1, hz2⟩
        let z' : ↥(C.doubleVOpen i i) := z
        have hz1' : z'.1 = x := hz1
        have hz2' : z'.1 = y := (C.doubleGlueData_t_val_eq i z').symm.trans hz2
        exact hz1'.symm.trans hz2'
      · intro hxy
        have hxy' : x = y := hxy
        refine ⟨⟨x, Or.inl rfl⟩, rfl, ?_⟩
        exact (C.doubleGlueData_t_val_eq i ⟨x, Or.inl rfl⟩).trans hxy'
    change IsClosed (C.doubleGlueData.chartRel i i)
    rw [hdiag]
    exact @isClosed_diagonal ↥C.U _ hT2U
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨x, y⟩ hxy
    have hrel_iff : ∀ (a : C.doubleGlueData.U i) (b : C.doubleGlueData.U j),
        (a, b) ∈ C.doubleGlueData.chartRel i j ↔
          ∃ w ∈ collarAnnulus, C.ψ w = (a : ↥C.U).val ∧ C.ψ (collarReflect w) = (b : ↥C.U).val := by
      intro a b
      rw [C.doubleGlueData.mem_chartRel_iff_exists]
      constructor
      · rintro ⟨z, hz1, hz2⟩
        let z' : ↥(C.doubleVOpen i j) := z
        have hz_col : z'.1 ∈ C.collarOpen := z'.2.resolve_left hij
        obtain ⟨⟨w, hw⟩, hwa⟩ := hz_col
        have ha : C.ψ w = (a : ↥C.U).val := by
          have hz1' : z'.1 = a := hz1
          exact (congrArg Subtype.val hwa).trans (congrArg Subtype.val hz1')
        have hb : C.ψ (collarReflect w) = (b : ↥C.U).val := by
          have hz2' : (C.collarInvolution ⟨z'.1, z'.2.resolve_left hij⟩).1 = (b : ↥C.U) :=
            (C.doubleGlueData_t_val_ne hij z').symm.trans hz2
          have hz_eq : (⟨z'.1, z'.2.resolve_left hij⟩ : ↥C.collarOpen) =
              ⟨⟨C.ψ w, C.hψ_maps hw⟩, ⟨⟨w, hw⟩, rfl⟩⟩ := Subtype.ext hwa.symm
          rw [hz_eq, C.collarInvolution_apply_ψ hw] at hz2'
          exact congrArg Subtype.val hz2'
        exact ⟨w, hw, ha, hb⟩
      · rintro ⟨w, hw, ha, hb⟩
        let a' : ↥C.U := ⟨C.ψ w, C.hψ_maps hw⟩
        have ha' : a' = a := Subtype.ext ha
        let z' : ↥(C.doubleVOpen i j) := ⟨a', Or.inr ⟨⟨w, hw⟩, rfl⟩⟩
        refine ⟨z', ha', ?_⟩
        have h1 : (C.doubleGlueData.f j i (C.doubleGlueData.t i j z') : ↥C.U) =
            (C.collarInvolution ⟨a', z'.2.resolve_left hij⟩).1 :=
          C.doubleGlueData_t_val_ne hij z'
        have hinv := congrArg (fun u : ↥C.collarOpen ↦ u.1) (C.collarInvolution_apply_ψ hw)
        exact h1.trans (hinv.trans (Subtype.ext hb))
    let xU : ↥C.U := x
    let yU : ↥C.U := y
    by_cases hx : xU ∈ C.collarOpen
    · by_cases hy : yU ∈ C.collarOpen
      · have hne : (C.collarInvolution ⟨xU, hx⟩).1 ≠ yU := by
          intro heq
          apply hxy
          rw [hrel_iff]
          obtain ⟨⟨w, hw⟩, hwx⟩ := id hx
          refine ⟨w, hw, congrArg Subtype.val hwx, ?_⟩
          have hx_eq : (⟨xU, hx⟩ : ↥C.collarOpen) =
              ⟨⟨C.ψ w, C.hψ_maps hw⟩, ⟨⟨w, hw⟩, rfl⟩⟩ := Subtype.ext hwx.symm
          rw [hx_eq, C.collarInvolution_apply_ψ hw] at heq
          exact congrArg Subtype.val heq
        obtain ⟨V₁, V₂, hV₁, hV₂, h1, h2, hdisj⟩ := t2_separation hne
        have hW₁_open : IsOpen {a : ↥C.U | ∃ ha : a ∈ C.collarOpen,
            (C.collarInvolution ⟨a, ha⟩).1 ∈ V₁} := by
          have hpre : IsOpen ((fun z : ↥C.collarOpen ↦ (C.collarInvolution z).1) ⁻¹' V₁) :=
            hV₁.preimage (continuous_subtype_val.comp C.continuous_collarInvolution)
          have heq : {a : ↥C.U | ∃ ha : a ∈ C.collarOpen, (C.collarInvolution ⟨a, ha⟩).1 ∈ V₁} =
              Subtype.val '' ((fun z : ↥C.collarOpen ↦ (C.collarInvolution z).1) ⁻¹' V₁) := by
            ext a; constructor
            · rintro ⟨ha, hmem⟩; exact ⟨⟨a, ha⟩, hmem, rfl⟩
            · rintro ⟨⟨a, ha⟩, hmem, rfl⟩; exact ⟨ha, hmem⟩
          rw [heq]
          exact C.collarOpen.isOpen.isOpenMap_subtype_val _ hpre
        refine Filter.mem_of_superset ((hW₁_open.prod hV₂).mem_nhds ⟨⟨hx, h1⟩, h2⟩) ?_
        rintro ⟨a, b⟩ ⟨⟨ha, haV₁⟩, hbV₂⟩ hab
        rw [hrel_iff] at hab
        obtain ⟨w, hw, hwa, hwb⟩ := hab
        have ha_eq : (⟨a, ha⟩ : ↥C.collarOpen) =
            ⟨⟨C.ψ w, C.hψ_maps hw⟩, ⟨⟨w, hw⟩, rfl⟩⟩ :=
          Subtype.ext (Subtype.ext hwa.symm)
        rw [ha_eq, C.collarInvolution_apply_ψ hw] at haV₁
        have hbV₁ : (b : ↥C.U) ∈ V₁ := by
          have hbeq : (⟨C.ψ (collarReflect w), C.hψ_maps (collarReflect_mapsTo hw)⟩ : ↥C.U) = b :=
            Subtype.ext hwb
          rwa [← hbeq]
        exact Set.disjoint_left.mp hdisj hbV₁ hbV₂
      · have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Plane M
        obtain ⟨K, hK_nhds, hK_sub_U, hK_comp⟩ :=
          local_compact_nhds (C.hU_open.mem_nhds xU.2)
        obtain ⟨R, hRlt, hRout⟩ := C.hψ_proper K hK_comp hK_sub_U
        let R' : ℝ := max (3 / 2) R
        have hR'lt : R' < 9 / 4 := max_lt (by norm_num) hRlt
        let s : ℝ := (9 / 4 : ℝ) / R'
        have hs1 : 1 < s := by
          rw [one_lt_div (by positivity : (0 : ℝ) < R')]; exact hR'lt
        have hs2 : s < 9 / 4 := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < R')]
          nlinarith [le_max_left (3 / 2 : ℝ) R]
        let F : Set ↥C.U := {z : ↥C.U | ∃ w ∈ collarAnnulus, s ≤ ‖w‖ ∧ C.ψ w = z.val}
        have hF_cl : IsClosed F := C.isClosed_outerCollar hs1 hs2
        have hy_not : yU ∉ F := by rintro ⟨w, hw, -, hwy⟩; exact hy ⟨⟨w, hw⟩, Subtype.ext hwy⟩
        have hW : (Subtype.val ⁻¹' K) ×ˢ Fᶜ ∈ 𝓝 (x, y) :=
          prod_mem_nhds (continuous_subtype_val.continuousAt.preimage_mem_nhds hK_nhds)
            (hF_cl.isOpen_compl.mem_nhds hy_not)
        refine Filter.mem_of_superset hW ?_
        rintro ⟨a, b⟩ ⟨haK, hbF⟩ hab
        rw [hrel_iff] at hab
        obtain ⟨w, hw, hwa, hwb⟩ := hab
        have hnorm_lt : ‖w‖ < R' := by
          by_contra! hge
          exact hRout w (le_trans (le_max_right _ _) hge) hw.2 (hwa ▸ haK)
        have hρ_ge : s ≤ ‖collarReflect w‖ := by
          rw [norm_collarReflect]
          exact div_le_div_of_nonneg_left (by norm_num) (by linarith [hw.1]) hnorm_lt.le
        exact hbF ⟨collarReflect w, collarReflect_mapsTo hw, hρ_ge, hwb⟩
    · have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Plane M
      obtain ⟨K, hK_nhds, hK_sub_U, hK_comp⟩ :=
        local_compact_nhds (C.hU_open.mem_nhds yU.2)
      obtain ⟨R, hRlt, hRout⟩ := C.hψ_proper K hK_comp hK_sub_U
      let R' : ℝ := max (3 / 2) R
      have hR'lt : R' < 9 / 4 := max_lt (by norm_num) hRlt
      let s : ℝ := (9 / 4 : ℝ) / R'
      have hs1 : 1 < s := by
        rw [one_lt_div (by positivity : (0 : ℝ) < R')]; exact hR'lt
      have hs2 : s < 9 / 4 := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < R')]
        nlinarith [le_max_left (3 / 2 : ℝ) R]
      let F : Set ↥C.U := {z : ↥C.U | ∃ w ∈ collarAnnulus, s ≤ ‖w‖ ∧ C.ψ w = z.val}
      have hF_cl : IsClosed F := C.isClosed_outerCollar hs1 hs2
      have hx_not : xU ∉ F := by rintro ⟨w, hw, -, hwx⟩; exact hx ⟨⟨w, hw⟩, Subtype.ext hwx⟩
      have hW : Fᶜ ×ˢ (Subtype.val ⁻¹' K) ∈ 𝓝 (x, y) :=
        prod_mem_nhds (hF_cl.isOpen_compl.mem_nhds hx_not)
          (continuous_subtype_val.continuousAt.preimage_mem_nhds hK_nhds)
      refine Filter.mem_of_superset hW ?_
      rintro ⟨a, b⟩ ⟨haF, hbK⟩ hab
      rw [hrel_iff] at hab
      obtain ⟨w, hw, hwa, hwb⟩ := hab
      have hnorm_lt : ‖collarReflect w‖ < R' := by
        by_contra! hge
        exact hRout (collarReflect w) (le_trans (le_max_right _ _) hge)
          (collarReflect_mapsTo hw).2 (hwb ▸ hbK)
      have hw_ge : s ≤ ‖w‖ := by
        rw [norm_collarReflect] at hnorm_lt
        have hwpos : 0 < ‖w‖ := by linarith [hw.1]
        rw [div_lt_iff₀ hwpos] at hnorm_lt
        dsimp [s]
        exact (div_le_iff₀ (by positivity : (0 : ℝ) < R')).mpr (by linarith)
      exact haF ⟨w, hw, hw_ge, hwa⟩

/-- `C.doubleSpace` is compact: it is covered by the two copies of `C.SigmaBar`. -/
theorem compactSpace_doubleSpace : CompactSpace C.doubleSpace := by
  let S : Set ↥C.U := Subtype.val ⁻¹' C.SigmaBar
  have hS_comp : IsCompact S := by
    have : CompactSpace ↥C.SigmaBar := isCompact_iff_compactSpace.mp C.hSigma_compact
    have hcomp : IsCompact (range (fun x : ↥C.SigmaBar ↦ (⟨x.val, C.hSigma_sub x.2⟩ : ↥C.U))) :=
      isCompact_range (continuous_subtype_val.subtype_mk _)
    have heq : S = range (fun x : ↥C.SigmaBar ↦ (⟨x.val, C.hSigma_sub x.2⟩ : ↥C.U)) := by
      ext y; constructor
      · intro hy; exact ⟨⟨y.val, hy⟩, Subtype.ext rfl⟩
      · rintro ⟨⟨z, hz⟩, rfl⟩; exact hz
    rwa [heq]
  have hcov : C.doubleι false '' S ∪ C.doubleι true '' S = (univ : Set C.doubleSpace) :=
    eq_univ_of_forall C.mem_double_cover
  refine isCompact_univ_iff.mp ?_
  rw [← hcov]
  exact (hS_comp.image (C.doubleGlueData.toGlueData.ι ⟨false⟩).hom.continuous).union
    (hS_comp.image (C.doubleGlueData.toGlueData.ι ⟨true⟩).hom.continuous)

/-- `C.doubleSpace` is connected: the two connected copies of `C.SigmaBar` meet
along `{‖w‖ = 3 / 2}`. -/
theorem connectedSpace_doubleSpace : ConnectedSpace C.doubleSpace := by
  let S : Set ↥C.U := Subtype.val ⁻¹' C.SigmaBar
  have hS_conn : IsConnected S := by
    have heq : S = (fun x : ↥C.SigmaBar ↦ (⟨x.val, C.hSigma_sub x.2⟩ : ↥C.U)) '' univ := by
      ext y; constructor
      · intro hy; exact ⟨⟨y.val, hy⟩, mem_univ _, Subtype.ext rfl⟩
      · rintro ⟨⟨z, hz⟩, -, rfl⟩; exact hz
    have hconn_sub : IsConnected (univ : Set ↥C.SigmaBar) := by
      have : ConnectedSpace ↥C.SigmaBar := isConnected_iff_connectedSpace.mp C.hSigma_conn
      exact isConnected_univ
    rw [heq]
    exact hconn_sub.image _ (continuous_subtype_val.subtype_mk _).continuousOn
  have hw0 : ((3 / 2 : ℝ) : ℂ) ∈ collarAnnulus := by
    simp [collarAnnulus]; norm_num
  have hmid_sig : C.ψ ((3 / 2 : ℝ) : ℂ) ∈ C.SigmaBar := by
    have : C.ψ ((3 / 2 : ℝ) : ℂ) ∈ C.SigmaBar ∩ C.ψ '' collarAnnulus := by
      rw [C.hψ_inter]; exact ⟨((3 / 2 : ℝ) : ℂ), by simp; norm_num, rfl⟩
    exact this.1
  have hmeet : C.doubleι false ⟨C.ψ ((3 / 2 : ℝ) : ℂ), C.hψ_maps hw0⟩ =
      C.doubleι true ⟨C.ψ ((3 / 2 : ℝ) : ℂ), C.hψ_maps hw0⟩ := by
    have h := C.doubleι_collarReflect false hw0
    have hfix : collarReflect ((3 / 2 : ℝ) : ℂ) = ((3 / 2 : ℝ) : ℂ) :=
      (collarReflect_eq_self_iff hw0).2 (by simp)
    refine h.trans ?_
    apply congrArg (C.doubleι true)
    exact Subtype.ext (congrArg C.ψ hfix)
  have hcov : C.doubleι false '' S ∪ C.doubleι true '' S = (univ : Set C.doubleSpace) :=
    eq_univ_of_forall C.mem_double_cover
  have h1 := hS_conn.image _ (C.doubleGlueData.toGlueData.ι ⟨false⟩).hom.continuous.continuousOn
  have h2 := hS_conn.image _ (C.doubleGlueData.toGlueData.ι ⟨true⟩).hom.continuous.continuousOn
  have hunion : IsConnected (univ : Set C.doubleSpace) := by
    rw [← hcov]
    exact h1.union ⟨_, ⟨⟨_, hmid_sig, rfl⟩, ⟨_, hmid_sig, hmeet.symm⟩⟩⟩ h2
  exact connectedSpace_iff_univ.mpr hunion

/-- `C.doubleSpace` is second-countable: it is covered by two open copies of `↥C.U`. -/
theorem secondCountableTopology_doubleSpace : SecondCountableTopology C.doubleSpace := by
  have : SecondCountableTopology ↥C.U := inferInstance
  have hcov : (univ : Set C.doubleSpace) =
      range (C.doubleGlueData.toGlueData.ι ⟨false⟩) ∪
        range (C.doubleGlueData.toGlueData.ι ⟨true⟩) := by
    ext p; simp only [mem_univ, true_iff, mem_union, mem_range]
    obtain ⟨⟨i⟩, x, rfl⟩ := C.doubleGlueData.ι_jointly_surjective p
    cases i
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨x, rfl⟩
  have hopen (i : Bool) : IsOpenEmbedding (C.doubleGlueData.toGlueData.ι ⟨i⟩) :=
    C.doubleGlueData.ι_isOpenEmbedding ⟨i⟩
  have hsc : ∀ (i : Bool), ∃ B : Set (Set C.doubleSpace), B.Countable ∧
      (∀ b ∈ B, IsOpen b) ∧
      ∀ U : Set C.doubleSpace, IsOpen U → ∀ x ∈ U ∩ range (C.doubleGlueData.toGlueData.ι ⟨i⟩),
        ∃ b ∈ B, x ∈ b ∧ b ⊆ U := fun i ↦ by
    obtain ⟨B₀, hB₀c, -, hB₀b⟩ :=
      TopologicalSpace.exists_countable_basis ↥C.U
    refine ⟨((C.doubleGlueData.toGlueData.ι ⟨i⟩) '' ·) '' B₀, hB₀c.image _, ?_, ?_⟩
    · rintro b ⟨b₀, hb₀, rfl⟩
      exact (hopen i).isOpenMap _ (hB₀b.isOpen hb₀)
    · intro U hU x ⟨hxU, y, hy⟩
      have hpre : (C.doubleGlueData.toGlueData.ι ⟨i⟩) ⁻¹' U ∈ 𝓝 y :=
        (hU.preimage (hopen i).continuous).mem_nhds (by simpa [hy] using hxU)
      obtain ⟨b₀, hb₀, hyb₀, hsub⟩ := hB₀b.mem_nhds_iff.mp hpre
      exact ⟨_, ⟨b₀, hb₀, rfl⟩, ⟨y, hyb₀, hy⟩, fun z ⟨w, hw, hwz⟩ ↦ hwz ▸ hsub hw⟩
  obtain ⟨B₁, hB₁c, hB₁o, hB₁⟩ := hsc false
  obtain ⟨B₂, hB₂c, hB₂o, hB₂⟩ := hsc true
  have hbasis : IsTopologicalBasis (B₁ ∪ B₂) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro b (hb | hb)
      · exact hB₁o b hb
      · exact hB₂o b hb
    · intro x U hxU hU
      have hxmem : x ∈ range (C.doubleGlueData.toGlueData.ι ⟨false⟩) ∪
          range (C.doubleGlueData.toGlueData.ι ⟨true⟩) := hcov ▸ mem_univ x
      rcases hxmem with h1 | h2
      · obtain ⟨b, hb, hxb, hbU⟩ := hB₁ U hU x ⟨hxU, h1⟩
        exact ⟨b, Or.inl hb, hxb, hbU⟩
      · obtain ⟨b, hb, hxb, hbU⟩ := hB₂ U hU x ⟨hxU, h2⟩
        exact ⟨b, Or.inr hb, hxb, hbU⟩
  exact ⟨⟨B₁ ∪ B₂, hB₁c.union hB₂c, hbasis.eq_generateFrom⟩⟩

/-- Explicit formula for `collarInvolution` in terms of `C.ψ`, `collarReflect`, and `C.ψ_inv`. -/
theorem collarInvolution_val_eq (x : ↥C.collarOpen) :
    (C.collarInvolution x).1.1 = C.ψ (collarReflect (C.ψ_inv x.1.1)) := by
  obtain ⟨⟨w, hw⟩, hwx⟩ := x.2
  have hx_eq : x = ⟨⟨C.ψ w, C.hψ_maps hw⟩, ⟨⟨w, hw⟩, rfl⟩⟩ := Subtype.ext hwx.symm
  rw [hx_eq, C.collarInvolution_apply_ψ hw, C.hψ_left w hw]

/-- The reflection `x ↦ ψ (collarReflect (ψ_inv x))` is smooth on `C.ψ '' collarAnnulus`. -/
theorem contMDiffOn_collarReflect_conj :
    ContMDiffOn IP IP ∞ (fun x : M ↦ C.ψ (collarReflect (C.ψ_inv x))) (C.ψ '' collarAnnulus) := by
  have h1 : ContMDiffOn IP IC ∞ C.ψ_inv (C.ψ '' collarAnnulus) := C.hψ_inv_smooth
  have h2 : ContMDiffOn IC IC ∞ collarReflect collarAnnulus :=
    contDiffOn_collarReflect.contMDiffOn
  have hmaps1 : MapsTo C.ψ_inv (C.ψ '' collarAnnulus) collarAnnulus := by
    rintro _ ⟨w, hw, rfl⟩; rwa [C.hψ_left w hw]
  have h21 : ContMDiffOn IP IC ∞ (fun x : M ↦ collarReflect (C.ψ_inv x)) (C.ψ '' collarAnnulus) :=
    h2.comp h1 hmaps1
  have hmaps2 : MapsTo (fun x : M ↦ collarReflect (C.ψ_inv x)) (C.ψ '' collarAnnulus) collarAnnulus :=
    collarReflect_mapsTo.comp hmaps1
  exact C.hψ_smooth.comp h21 hmaps2

/-- The reflection `collarInvolution` is smooth as a self-map of `↥C.collarOpen`. -/
theorem contMDiff_collarInvolution :
    ContMDiff IP IP ∞ (fun x : ↥C.collarOpen ↦ (C.collarInvolution x).1) := by
  have hsub_open : IsOpen (C.ψ '' collarAnnulus) := by
    have heq : C.ψ '' collarAnnulus = Subtype.val '' (C.collarOpen : Set ↥C.U) := by
      ext y; constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨⟨C.ψ w, C.hψ_maps hw⟩, ⟨⟨w, hw⟩, rfl⟩, rfl⟩
      · rintro ⟨x, ⟨⟨w, hw⟩, hwx⟩, rfl⟩; exact ⟨w, hw, congrArg Subtype.val hwx⟩
    rw [heq]
    exact C.hU_open.isOpenMap_subtype_val _ C.collarOpen.isOpen
  intro x
  have hx_mem : x.1.1 ∈ C.ψ '' collarAnnulus := by
    obtain ⟨⟨w, hw⟩, hwx⟩ := x.2
    exact ⟨w, hw, congrArg Subtype.val hwx⟩
  have hval1 : ContMDiffAt IP IP ∞ (fun z : ↥C.U ↦ z.1) x.1 :=
    (TauCeti.isLocalDiffeomorph_subtype_val (U := C.uOpen) (I := IP) (n := ∞)).contMDiff.contMDiffAt
  have hval2 : ContMDiffAt IP IP ∞ (fun y : ↥C.collarOpen ↦ y.1) x :=
    (TauCeti.isLocalDiffeomorph_subtype_val (U := C.collarOpen) (I := IP) (n := ∞)).contMDiff.contMDiffAt
  have hsm_M : ContMDiffAt IP IP ∞ (fun m : M ↦ C.ψ (collarReflect (C.ψ_inv m))) x.1.1 :=
    C.contMDiffOn_collarReflect_conj.contMDiffAt (hsub_open.mem_nhds hx_mem)
  have h12 : ContMDiffAt IP IP ∞ (fun y : ↥C.collarOpen ↦ y.1.1) x :=
    ContMDiffAt.comp x hval1 hval2
  have hcomp_M : ContMDiffAt IP IP ∞ (fun y : ↥C.collarOpen ↦ C.ψ (collarReflect (C.ψ_inv y.1.1))) x := by
    exact hsm_M.comp (g := fun m : M ↦ C.ψ (collarReflect (C.ψ_inv m))) (f := fun y : ↥C.collarOpen ↦ y.1.1) x h12
  have hfun : (fun y : ↥C.collarOpen ↦ (C.collarInvolution y).1.1) =
      fun y : ↥C.collarOpen ↦ C.ψ (collarReflect (C.ψ_inv y.1.1)) :=
    funext C.collarInvolution_val_eq
  have hsm_U : ContMDiffAt IP IP ∞ (fun y : ↥C.collarOpen ↦ (C.collarInvolution y).1.1) x :=
    hfun ▸ hcomp_M
  have hloc := TauCeti.isLocalDiffeomorph_subtype_val (U := C.uOpen) (I := IP) (n := ∞)
    (C.collarInvolution x).1
  have hcont : ContinuousAt (fun y : ↥C.collarOpen ↦ (C.collarInvolution y).1) x :=
    (continuous_subtype_val.comp C.continuous_collarInvolution).continuousAt
  have heq : (hloc.localInverse ∘ fun y : ↥C.collarOpen ↦ (C.collarInvolution y).1.1) =ᶠ[𝓝 x]
      fun y : ↥C.collarOpen ↦ (C.collarInvolution y).1 :=
    hcont.tendsto.eventually hloc.localInverse_eventuallyEq_left
  exact (hloc.contMDiffAt_localInverse.comp x hsm_U).congr_of_eventuallyEq heq.symm

/-- Helper: smoothness of a map into an open subset reduces to smoothness of its coercion. -/
private theorem contMDiffAt_of_comp_opens {N : Type*} [TopologicalSpace N] [ChartedSpace Plane N]
    (V : Opens N) {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X]
    {g : X → ↥V} {x : X}
    (hg : ContMDiffAt IP IP ∞ (fun y ↦ (g y).1) x)
    (hc : ContinuousAt g x) :
    ContMDiffAt IP IP ∞ g x := by
  have hloc := TauCeti.isLocalDiffeomorph_subtype_val (U := V) (I := IP) (n := ∞) (g x)
  have heq : (hloc.localInverse ∘ fun y ↦ (g y).1) =ᶠ[𝓝 x] g :=
    hc.tendsto.eventually hloc.localInverse_eventuallyEq_left
  exact (hloc.contMDiffAt_localInverse.comp x hg).congr_of_eventuallyEq heq.symm

/-- The gluing data `C.doubleGlueData` has smooth overlap inclusions and transitions. -/
theorem isCompatible_doubleGlueData : C.doubleGlueData.IsCompatible IP ∞ := by
  refine TopCat.GlueData.isCompatible_iff.2 ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · exact TauCeti.isLocalDiffeomorph_subtype_val (U := C.doubleVOpen i j) (I := IP) (n := ∞)
  · by_cases hij : i = j
    · subst hij
      have heq : ⇑(C.doubleGlueData.t i i) = id := by
        ext x; exact Subtype.ext (C.doubleGlueData_t_val_eq i x)
      rw [heq]
      exact (Diffeomorph.refl IP ↥(C.doubleVOpen i i) ∞).isLocalDiffeomorph
    · have hji : j ≠ i := Ne.symm hij
      let t_ij : ↥(C.doubleVOpen i j) → ↥(C.doubleVOpen j i) := fun x ↦ C.doubleGlueData.t i j x
      let t_ji : ↥(C.doubleVOpen j i) → ↥(C.doubleVOpen i j) := fun y ↦ C.doubleGlueData.t j i y
      let e_t : ↥(C.doubleVOpen i j) ≃ₘ⟮IP, IP⟯ ↥(C.doubleVOpen j i) :=
        { toFun := t_ij
          invFun := t_ji
          left_inv := fun x ↦ by
            apply Subtype.ext
            have h1 := C.doubleGlueData_t_val_ne hji (t_ij x)
            have h2 := C.doubleGlueData_t_val_ne hij x
            have hcol_eq : (⟨(t_ij x).1, (t_ij x).2.resolve_left hji⟩ : ↥C.collarOpen) =
                C.collarInvolution ⟨x.1, x.2.resolve_left hij⟩ := Subtype.ext h2
            exact h1.trans ((congrArg (fun a : ↥C.collarOpen ↦ a.1)
              (congrArg C.collarInvolution hcol_eq)).trans
              (congrArg (fun a : ↥C.collarOpen ↦ a.1)
                (C.collarInvolution_involutive ⟨x.1, x.2.resolve_left hij⟩)))
          right_inv := fun y ↦ by
            apply Subtype.ext
            have h1 := C.doubleGlueData_t_val_ne hij (t_ji y)
            have h2 := C.doubleGlueData_t_val_ne hji y
            have hcol_eq : (⟨(t_ji y).1, (t_ji y).2.resolve_left hij⟩ : ↥C.collarOpen) =
                C.collarInvolution ⟨y.1, y.2.resolve_left hji⟩ := Subtype.ext h2
            exact h1.trans ((congrArg (fun a : ↥C.collarOpen ↦ a.1)
              (congrArg C.collarInvolution hcol_eq)).trans
              (congrArg (fun a : ↥C.collarOpen ↦ a.1)
                (C.collarInvolution_involutive ⟨y.1, y.2.resolve_left hji⟩)))
          contMDiff_toFun := fun x ↦ by
            have hincl_sm : ContMDiffAt IP IP ∞
                (fun z : ↥(C.doubleVOpen i j) ↦ (⟨z.1, z.2.resolve_left hij⟩ : ↥C.collarOpen)) x :=
              contMDiffAt_of_comp_opens C.collarOpen
                (TauCeti.isLocalDiffeomorph_subtype_val (U := C.doubleVOpen i j) (I := IP) (n := ∞)).contMDiff.contMDiffAt
                (continuous_subtype_val.subtype_mk _).continuousAt
            have hcol_sm : ContMDiffAt IP IP ∞
                (fun z : ↥(C.doubleVOpen i j) ↦ (C.collarInvolution ⟨z.1, z.2.resolve_left hij⟩).1) x :=
              (C.contMDiff_collarInvolution.contMDiffAt).comp x hincl_sm
            have hfun : (fun z : ↥(C.doubleVOpen i j) ↦ (t_ij z).1) =
                fun z : ↥(C.doubleVOpen i j) ↦ (C.collarInvolution ⟨z.1, z.2.resolve_left hij⟩).1 :=
              funext (C.doubleGlueData_t_val_ne hij)
            exact contMDiffAt_of_comp_opens (C.doubleVOpen j i) (hfun ▸ hcol_sm)
              (C.doubleGlueData.t i j).hom.continuous.continuousAt
          contMDiff_invFun := fun y ↦ by
            have hincl_sm : ContMDiffAt IP IP ∞
                (fun z : ↥(C.doubleVOpen j i) ↦ (⟨z.1, z.2.resolve_left hji⟩ : ↥C.collarOpen)) y :=
              contMDiffAt_of_comp_opens C.collarOpen
                (TauCeti.isLocalDiffeomorph_subtype_val (U := C.doubleVOpen j i) (I := IP) (n := ∞)).contMDiff.contMDiffAt
                (continuous_subtype_val.subtype_mk _).continuousAt
            have hcol_sm : ContMDiffAt IP IP ∞
                (fun z : ↥(C.doubleVOpen j i) ↦ (C.collarInvolution ⟨z.1, z.2.resolve_left hji⟩).1) y :=
              (C.contMDiff_collarInvolution.contMDiffAt).comp y hincl_sm
            have hfun : (fun z : ↥(C.doubleVOpen j i) ↦ (t_ji z).1) =
                fun z : ↥(C.doubleVOpen j i) ↦ (C.collarInvolution ⟨z.1, z.2.resolve_left hji⟩).1 :=
              funext (C.doubleGlueData_t_val_ne hji)
            exact contMDiffAt_of_comp_opens (C.doubleVOpen i j) (hfun ▸ hcol_sm)
              (C.doubleGlueData.t j i).hom.continuous.continuousAt }
      exact e_t.isLocalDiffeomorph

/-- The reflection double `C.doubleSpace` is a smooth 2-manifold without boundary. -/
instance instIsManifoldDoubleSpace : IsManifold IP ∞ C.doubleSpace :=
  C.isCompatible_doubleGlueData.isManifold

theorem doubleSwapHom_cond :
    ∀ a : (Limits.MultispanShape.prod C.doubleGlueData.J).L,
      C.doubleGlueData.diagram.fst a ≫
          C.doubleGlueData.toGlueData.ι ⟨!((Limits.MultispanShape.prod C.doubleGlueData.J).fst a).down⟩ =
        C.doubleGlueData.diagram.snd a ≫
          C.doubleGlueData.toGlueData.ι ⟨!((Limits.MultispanShape.prod C.doubleGlueData.J).snd a).down⟩ := by
  rintro ⟨i, j⟩
  ext z
  let z' : ↥(C.doubleVOpen i j) := z
  dsimp only [CategoryTheory.GlueData.diagram, Limits.MultispanShape.prod_fst,
    Limits.MultispanShape.prod_snd, TopCat.hom_comp, ContinuousMap.comp_apply]
  by_cases hij : i = j
  · subst hij
    have heq : (C.doubleGlueData.f i i (C.doubleGlueData.t i i z') : ↥C.U) = z'.1 :=
      C.doubleGlueData_t_val_eq i z'
    exact congrArg (C.doubleGlueData.toGlueData.ι ⟨!i.down⟩) heq.symm
  · have hcol : z'.1 ∈ C.collarOpen := z'.2.resolve_left hij
    obtain ⟨⟨w, hw⟩, hwx⟩ := hcol
    have h1 : C.doubleGlueData.toGlueData.ι ⟨!i.down⟩ (C.doubleGlueData.f i j z') =
        C.doubleι (!i.down) ⟨C.ψ w, C.hψ_maps hw⟩ :=
      congrArg (C.doubleι (!i.down)) hwx.symm
    have h2 : C.doubleGlueData.toGlueData.ι ⟨!j.down⟩
        (C.doubleGlueData.f j i (C.doubleGlueData.t i j z')) =
        C.doubleι (!j.down) ⟨C.ψ (collarReflect w), C.hψ_maps (collarReflect_mapsTo hw)⟩ := by
      have ht : (C.doubleGlueData.f j i (C.doubleGlueData.t i j z') : ↥C.U) =
          ⟨C.ψ (collarReflect w), C.hψ_maps (collarReflect_mapsTo hw)⟩ := by
        have hstep := C.doubleGlueData_t_val_ne hij z'
        have hz_eq : (⟨z'.1, z'.2.resolve_left hij⟩ : ↥C.collarOpen) =
            ⟨⟨C.ψ w, C.hψ_maps hw⟩, ⟨⟨w, hw⟩, rfl⟩⟩ := Subtype.ext hwx.symm
        exact hstep.trans (by rw [hz_eq, C.collarInvolution_apply_ψ hw])
      exact congrArg (C.doubleι (!j.down)) ht
    have hflip : (!j.down) = !(!i.down) := by
      rcases i with ⟨bi⟩; rcases j with ⟨bj⟩
      cases bi <;> cases bj
      · exact absurd rfl hij
      · rfl
      · rfl
      · exact absurd rfl hij
    exact h1.trans ((C.doubleι_collarReflect (!i.down) hw).trans
      (by rw [← hflip]; exact h2.symm))

/-- The underlying morphism of the sheet-swapping involution on `C.doubleSpace`. -/
noncomputable def doubleSwapHom : C.doubleGlueData.toGlueData.glued ⟶ C.doubleGlueData.toGlueData.glued :=
  Limits.Multicoequalizer.desc C.doubleGlueData.toGlueData.diagram _
    (fun i : ULift.{u} Bool ↦ C.doubleGlueData.toGlueData.ι ⟨!i.down⟩) (doubleSwapHom_cond C)

/-- The underlying map of the sheet-swapping involution on `C.doubleSpace`. -/
noncomputable def doubleSwapFun : C.doubleSpace → C.doubleSpace :=
  C.doubleSwapHom.hom

@[simp]
theorem doubleSwapFun_ι (i : Bool) (x : ↥C.U) :
    C.doubleSwapFun (C.doubleι i x) = C.doubleι (!i) x := by
  have hcomp := Limits.Multicoequalizer.π_desc C.doubleGlueData.toGlueData.diagram _
    (fun j : ULift.{u} Bool ↦ C.doubleGlueData.toGlueData.ι ⟨!j.down⟩) (doubleSwapHom_cond C) ⟨i⟩
  exact congrArg (fun f : C.doubleGlueData.U ⟨i⟩ ⟶ C.doubleGlueData.toGlueData.glued ↦ f x) hcomp

theorem doubleSwapFun_involutive : Involutive C.doubleSwapFun := by
  intro p
  obtain ⟨⟨i⟩, x, rfl⟩ := C.doubleGlueData.ι_jointly_surjective p
  let x' : ↥C.U := x
  change C.doubleSwapFun (C.doubleSwapFun (C.doubleι i x')) = C.doubleι i x'
  rw [C.doubleSwapFun_ι, C.doubleSwapFun_ι, Bool.not_not]

theorem contMDiff_doubleSwapFun : ContMDiff IP IP ∞ C.doubleSwapFun := by
  rw [C.isCompatible_doubleGlueData.contMDiff_iff le_rfl]
  rintro ⟨i⟩
  have hfun : C.doubleSwapFun ∘ C.doubleGlueData.toGlueData.ι ⟨i⟩ =
      C.doubleGlueData.toGlueData.ι ⟨!i⟩ :=
    funext fun x ↦ C.doubleSwapFun_ι i x
  rw [hfun]
  exact C.isCompatible_doubleGlueData.contMDiff_ι ⟨!i⟩

/-- The smooth sheet-swapping involution `τ` of `C.doubleSpace`. -/
noncomputable def doubleSwap : C.doubleSpace ≃ₘ⟮IP, IP⟯ C.doubleSpace where
  toFun := C.doubleSwapFun
  invFun := C.doubleSwapFun
  left_inv := C.doubleSwapFun_involutive
  right_inv := C.doubleSwapFun_involutive
  contMDiff_toFun := C.contMDiff_doubleSwapFun
  contMDiff_invFun := C.contMDiff_doubleSwapFun

@[simp]
theorem doubleSwap_ι (i : Bool) (x : ↥C.U) :
    C.doubleSwap (C.doubleι i x) = C.doubleι (!i) x :=
  C.doubleSwapFun_ι i x

theorem doubleSwap_involutive : Involutive C.doubleSwap :=
  C.doubleSwapFun_involutive

/-- The fixed locus of `C.doubleSwap` is the reflection circle `{‖w‖ = 3 / 2}` in the collar. -/
theorem doubleSwap_eq_self_iff (p : C.doubleSpace) :
    C.doubleSwap p = p ↔
      ∃ (w : ℂ) (hw : w ∈ collarAnnulus), ‖w‖ = 3 / 2 ∧ p = C.doubleι false ⟨C.ψ w, C.hψ_maps hw⟩ := by
  constructor
  · intro hfix
    obtain ⟨⟨i⟩, x, rfl⟩ := C.doubleGlueData.ι_jointly_surjective p
    let x' : ↥C.U := x
    change C.doubleSwap (C.doubleι i x') = C.doubleι i x' at hfix
    rw [C.doubleSwap_ι] at hfix
    have hrel : (x', x') ∈ C.doubleGlueData.chartRel ⟨!i⟩ ⟨i⟩ :=
      (C.doubleGlueData.mem_chartRel_iff (p := (x', x'))).2 hfix
    obtain ⟨z, hz1, hz2⟩ := C.doubleGlueData.mem_chartRel_iff_exists.1 hrel
    let z' : ↥(C.doubleVOpen ⟨!i⟩ ⟨i⟩) := z
    have hne : (⟨!i⟩ : ULift.{u} Bool) ≠ ⟨i⟩ := by cases i <;> decide
    obtain ⟨⟨w, hw⟩, hwx⟩ := z'.2.resolve_left hne
    have hzx : z'.1 = x' := hz1
    have hinv_eq : C.ψ (collarReflect w) = C.ψ w := by
      have h1 : (C.collarInvolution ⟨z'.1, z'.2.resolve_left hne⟩).1 = x' :=
        (C.doubleGlueData_t_val_ne hne z').symm.trans hz2
      have hz_eq : (⟨z'.1, z'.2.resolve_left hne⟩ : ↥C.collarOpen) =
          ⟨⟨C.ψ w, C.hψ_maps hw⟩, ⟨⟨w, hw⟩, rfl⟩⟩ := Subtype.ext hwx.symm
      rw [hz_eq, C.collarInvolution_apply_ψ hw] at h1
      exact congrArg Subtype.val (h1.trans (hzx.symm.trans hwx.symm))
    have hw_fix : collarReflect w = w := by
      have := C.hψ_emb.injective
        (a₁ := ⟨collarReflect w, collarReflect_mapsTo hw⟩)
        (a₂ := ⟨w, hw⟩)
        (Subtype.ext hinv_eq)
      exact congrArg Subtype.val this
    have hnorm : ‖w‖ = 3 / 2 := (collarReflect_eq_self_iff hw).1 hw_fix
    refine ⟨w, hw, hnorm, ?_⟩
    have hx_eq : x' = ⟨C.ψ w, C.hψ_maps hw⟩ := hzx.symm.trans hwx.symm
    cases i
    · change C.doubleι false x' = _; rw [hx_eq]
    · change C.doubleι true x' = _; rw [hx_eq]
      have := C.doubleι_collarReflect true hw
      simpa [hw_fix] using this
  · rintro ⟨w, hw, hnorm, hp⟩
    rw [hp, C.doubleSwap_ι]
    have hfix : collarReflect w = w := (collarReflect_eq_self_iff hw).2 hnorm
    have h := C.doubleι_collarReflect false hw
    simpa [hfix] using h.symm

end CollaredRegion

end CollarDouble

/-! ## Section 2: Euler characteristic of the reflection double -/

section DoubleEulerChar

open TauCeti

/-- The open collar annulus is homotopy equivalent to the unit circle in `ℝ²` (in universe `u`). -/
noncomputable def collarAnnulusHomotopyEquivSphere.{v} :
    ContinuousMap.HomotopyEquiv ↥collarAnnulus
      (sphere (0 : EuclideanSpace ℝ (ULift.{v} (Fin 2))) 1) := by
  let e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ULift.{v} (Fin 2)) :=
    { toFun := fun w ↦ (WithLp.equiv 2 (ULift.{v} (Fin 2) → ℝ)).symm
        (fun i ↦ if i.down = 0 then w.re else w.im)
      invFun := fun v ↦ ⟨v ⟨0⟩, v ⟨1⟩⟩
      left_inv := fun w ↦ by apply Complex.ext <;> simp
      right_inv := fun v ↦ by
        ext ⟨i⟩; fin_cases i <;> simp
      map_add' := fun w₁ w₂ ↦ by
        ext ⟨i⟩; fin_cases i <;> simp
      map_smul' := fun r w ↦ by
        ext ⟨i⟩; fin_cases i <;> simp
      norm_map' := fun w ↦ by
        rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
        congr 1
        have hsum : ∑ i : ULift.{v} (Fin 2), ‖(if i.down = 0 then w.re else w.im)‖ ^ 2 =
            w.re ^ 2 + w.im ^ 2 := by
          have huniv : (Finset.univ : Finset (ULift.{v} (Fin 2))) = {⟨0⟩, ⟨1⟩} := by
            ext ⟨i⟩; fin_cases i <;> simp
          rw [huniv, Finset.sum_pair (by decide)]
          simp
        exact hsum }
  let toFun : C(↥collarAnnulus, sphere (0 : EuclideanSpace ℝ (ULift.{v} (Fin 2))) 1) :=
    ⟨fun w ↦ ⟨e ((‖w.1‖⁻¹ : ℝ) • w.1), by
      rw [mem_sphere_zero_iff_norm, e.norm_map, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      have hpos : 0 < ‖w.1‖ := by linarith [w.2.1]
      exact inv_mul_cancel₀ hpos.ne'⟩,
     by
      refine (e.continuous.comp ?_).subtype_mk _
      have hinv : Continuous (fun w : ↥collarAnnulus ↦ (‖w.1‖⁻¹ : ℝ)) :=
        (continuous_norm.comp continuous_subtype_val).inv₀
          fun w ↦ (by linarith [w.2.1] : 0 < ‖w.1‖).ne'
      exact hinv.smul continuous_subtype_val⟩
  let invFun : C(sphere (0 : EuclideanSpace ℝ (ULift.{v} (Fin 2))) 1, ↥collarAnnulus) :=
    ⟨fun ζ ↦ ⟨((3 / 2 : ℝ) • e.symm ζ.1), by
      simp [collarAnnulus]; norm_num⟩,
     (Continuous.smul (f := fun _ : sphere (0 : EuclideanSpace ℝ (ULift.{v} (Fin 2))) 1 ↦ (3 / 2 : ℝ))
       continuous_const (e.symm.continuous.comp continuous_subtype_val)).subtype_mk fun ζ ↦ by
         simp [collarAnnulus]; norm_num⟩
  let H : ContinuousMap (unitInterval × ↥collarAnnulus) ↥collarAnnulus :=
    ⟨fun p ↦
      ⟨(((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ((3 / 2 : ℝ) / ‖p.2.1‖)) : ℝ) • p.2.1, by
        have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
        have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
        have h1 : 1 < ‖p.2.1‖ := p.2.2.1
        have h2 : ‖p.2.1‖ < 9 / 4 := p.2.2.2
        have hpos : 0 < ‖p.2.1‖ := by linarith
        have hc : 0 ≤ (1 - (p.1 : ℝ)) + (p.1 : ℝ) * ((3 / 2 : ℝ) / ‖p.2.1‖) := by positivity
        have hnorm : ‖(((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ((3 / 2 : ℝ) / ‖p.2.1‖)) : ℝ) • p.2.1‖ =
            (1 - (p.1 : ℝ)) * ‖p.2.1‖ + (p.1 : ℝ) * (3 / 2 : ℝ) := by
          rw [norm_smul, Real.norm_of_nonneg hc, add_mul, mul_assoc, div_mul_cancel₀ _ hpos.ne']
        simp only [collarAnnulus, mem_ofPred_eq, hnorm]
        constructor <;> nlinarith⟩,
     by
      have hcont_t : Continuous (fun p : unitInterval × ↥collarAnnulus ↦ (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hcont_w : Continuous (fun p : unitInterval × ↥collarAnnulus ↦ p.2.1) :=
        continuous_subtype_val.comp continuous_snd
      have hcont_n : Continuous (fun p : unitInterval × ↥collarAnnulus ↦ ‖p.2.1‖) :=
        continuous_norm.comp hcont_w
      have hsc : Continuous (fun p : unitInterval × ↥collarAnnulus ↦
          ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ((3 / 2 : ℝ) / ‖p.2.1‖) : ℝ)) :=
        (continuous_const.sub hcont_t).add
          (hcont_t.mul (continuous_const.div hcont_n fun p ↦ (by linarith [p.2.2.1] : 0 < ‖p.2.1‖).ne'))
      exact (hsc.smul hcont_w).subtype_mk _⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · refine ⟨(ContinuousMap.Homotopy.mk H ?_ ?_).symm⟩
    · intro w; apply Subtype.ext; simp [H]
    · intro w; apply Subtype.ext
      change ((1 - 1) + 1 * ((3 / 2 : ℝ) / ‖w.1‖)) • w.1 =
        (3 / 2 : ℝ) • e.symm (e ((‖w.1‖⁻¹ : ℝ) • w.1))
      rw [e.symm_apply_apply, smul_smul, sub_self, zero_add, one_mul, div_eq_mul_inv]
  · have hcomp : toFun.comp invFun = ContinuousMap.id _ := by
      refine ContinuousMap.ext fun ζ ↦ Subtype.ext ?_
      change e ((‖(3 / 2 : ℝ) • e.symm ζ.1‖⁻¹ : ℝ) • ((3 / 2 : ℝ) • e.symm ζ.1)) = ζ.1
      have hnorm : ‖(3 / 2 : ℝ) • e.symm ζ.1‖ = 3 / 2 := by
        rw [norm_smul, e.symm.norm_map, mem_sphere_zero_iff_norm.mp ζ.2]; norm_num
      rw [hnorm, smul_smul]
      norm_num
    rw [hcomp]

namespace CollaredRegion

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [IsManifold IP ∞ M] (C : CollaredRegion.{u} M)

/-- The closed outer half-collar `{3 / 2 ≤ ‖w‖ < 9 / 4}` inside `↥C.U`. -/
def outerHalfCollar : Set ↥C.U :=
  {x : ↥C.U | ∃ w ∈ collarAnnulus, 3 / 2 ≤ ‖w‖ ∧ C.ψ w = x.1}

theorem isClosed_outerHalfCollar : IsClosed C.outerHalfCollar :=
  C.isClosed_outerCollar (by norm_num) (by norm_num)

/-- Strong deformation retraction of `↥C.U` onto `↥C.SigmaBar`, shrinking the outer half-collar
radially onto `{‖w‖ = 3 / 2}`. -/
noncomputable def uHomotopyEquivSigmaBar : ContinuousMap.HomotopyEquiv ↥C.U ↥C.SigmaBar := by
  let S : Set ↥C.U := Subtype.val ⁻¹' C.SigmaBar
  have hS_closed : IsClosed S :=
    C.hSigma_compact.isClosed.preimage continuous_subtype_val
  have hO_closed : IsClosed C.outerHalfCollar := C.isClosed_outerHalfCollar
  have hcov : S ∪ C.outerHalfCollar = univ := by
    ext x; simp only [mem_union, mem_univ, iff_true]
    by_cases hx : x.1 ∈ C.SigmaBar
    · exact Or.inl hx
    · have hmem : x.1 ∈ C.ψ '' collarAnnulus := by
        have hxU : x.1 ∈ C.SigmaBar ∪ C.ψ '' collarAnnulus := by rw [← C.hψ_cover]; exact x.2
        exact hxU.resolve_left hx
      obtain ⟨w, hw, hwx⟩ := hmem
      have hgt : 3 / 2 < ‖w‖ := by
        by_contra! hle
        have : x.1 ∈ C.SigmaBar ∩ C.ψ '' collarAnnulus := by
          rw [C.hψ_inter]; exact ⟨w, ⟨hw.1, hle⟩, hwx⟩
        exact hx this.1
      exact Or.inr ⟨w, hw, hgt.le, hwx⟩
  let retractCollar (t : ℝ) (x : ↥C.U) : M :=
    let w := C.ψ_inv x.1
    C.ψ ((((1 - t) + t * ((3 / 2 : ℝ) / ‖w‖)) : ℝ) • w)
  have hretract_mem_collar {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {x : ↥C.U}
      (hx : x ∈ C.outerHalfCollar) :
      (((1 - t) + t * ((3 / 2 : ℝ) / ‖C.ψ_inv x.1‖)) : ℝ) • C.ψ_inv x.1 ∈ collarAnnulus := by
    obtain ⟨w, hw, hge, hwx⟩ := hx
    have hinv : C.ψ_inv x.1 = w := by rw [← hwx, C.hψ_left w hw]
    rw [hinv]
    have hpos : 0 < ‖w‖ := by linarith [hw.1]
    have hc : 0 ≤ (1 - t) + t * ((3 / 2 : ℝ) / ‖w‖) := by positivity
    have hnorm : ‖(((1 - t) + t * ((3 / 2 : ℝ) / ‖w‖)) : ℝ) • w‖ =
        (1 - t) * ‖w‖ + t * (3 / 2 : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg hc, add_mul, mul_assoc, div_mul_cancel₀ _ hpos.ne']
    simp only [collarAnnulus, mem_ofPred_eq, hnorm]
    constructor <;> nlinarith [hw.2]
  have hretract_eq_on {t : ℝ} {x : ↥C.U} (hxS : x ∈ S) (hxO : x ∈ C.outerHalfCollar) :
      retractCollar t x = x.1 := by
    obtain ⟨w, hw, hge, hwx⟩ := hxO
    have hle : ‖w‖ ≤ 3 / 2 := by
      have hmem : x.1 ∈ C.SigmaBar ∩ C.ψ '' collarAnnulus := ⟨hxS, w, hw, hwx⟩
      rw [C.hψ_inter] at hmem
      obtain ⟨w', hw', hww'⟩ := hmem
      have : w' = w := by
        have := C.hψ_emb.injective (a₁ := ⟨w', ⟨hw'.1, by linarith [hw'.2]⟩⟩) (a₂ := ⟨w, hw⟩)
          (Subtype.ext (hww'.trans hwx.symm))
        exact congrArg Subtype.val this
      exact this ▸ hw'.2
    have hnorm : ‖w‖ = 3 / 2 := le_antisymm hle hge
    have hinv : C.ψ_inv x.1 = w := by rw [← hwx, C.hψ_left w hw]
    dsimp only [retractCollar]
    rw [hinv, hnorm, div_self (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_one, sub_add_cancel, one_smul, hwx]
  have hretract_cont {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      ContinuousOn (retractCollar t) C.outerHalfCollar := by
    have hinv_cont : ContinuousOn (fun x : ↥C.U ↦ C.ψ_inv x.1) C.outerHalfCollar :=
      C.hψ_inv_smooth.continuousOn.comp continuous_subtype_val.continuousOn
        fun x ⟨w, hw, _, hwx⟩ ↦ ⟨w, hw, hwx⟩
    have hsc_cont : ContinuousOn (fun x : ↥C.U ↦
        ((1 - t) + t * ((3 / 2 : ℝ) / ‖C.ψ_inv x.1‖) : ℝ)) C.outerHalfCollar :=
      continuousOn_const.add (continuousOn_const.mul
        (continuousOn_const.div (continuous_norm.comp_continuousOn hinv_cont) fun x ⟨w, hw, _, hwx⟩ ↦ by
          rw [← hwx, C.hψ_left w hw]; linarith [hw.1]))
    have hsm_cont : ContinuousOn (fun x : ↥C.U ↦
        (((1 - t) + t * ((3 / 2 : ℝ) / ‖C.ψ_inv x.1‖)) : ℝ) • C.ψ_inv x.1) C.outerHalfCollar :=
      hsc_cont.smul hinv_cont
    exact C.hψ_smooth.continuousOn.comp hsm_cont fun x hx ↦ hretract_mem_collar ht0 ht1 hx
  have hretract_cont_prod :
      ContinuousOn (fun p : unitInterval × ↥C.U ↦ retractCollar p.1.1 p.2)
        (univ ×ˢ C.outerHalfCollar) := by
    have hinv_cont : ContinuousOn (fun p : unitInterval × ↥C.U ↦ C.ψ_inv p.2.1)
        (univ ×ˢ C.outerHalfCollar) :=
      C.hψ_inv_smooth.continuousOn.comp
        (continuous_subtype_val.comp continuous_snd).continuousOn
        fun p ⟨_, w, hw, _, hwx⟩ ↦ ⟨w, hw, hwx⟩
    have ht_cont : ContinuousOn (fun p : unitInterval × ↥C.U ↦ (p.1 : ℝ))
        (univ ×ˢ C.outerHalfCollar) :=
      (continuous_subtype_val.comp continuous_fst).continuousOn
    have hsc_cont : ContinuousOn (fun p : unitInterval × ↥C.U ↦
        ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ((3 / 2 : ℝ) / ‖C.ψ_inv p.2.1‖) : ℝ))
        (univ ×ˢ C.outerHalfCollar) :=
      (continuousOn_const.sub ht_cont).add (ht_cont.mul
        (continuousOn_const.div (continuous_norm.comp_continuousOn hinv_cont)
          fun p ⟨_, w, hw, _, hwx⟩ ↦ by
            rw [← hwx, C.hψ_left w hw]; linarith [hw.1]))
    have hsm_cont : ContinuousOn (fun p : unitInterval × ↥C.U ↦
        (((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ((3 / 2 : ℝ) / ‖C.ψ_inv p.2.1‖)) : ℝ) • C.ψ_inv p.2.1)
        (univ ×ˢ C.outerHalfCollar) :=
      hsc_cont.smul hinv_cont
    exact C.hψ_smooth.continuousOn.comp hsm_cont
      fun p ⟨_, hx⟩ ↦ hretract_mem_collar p.1.2.1 p.1.2.2 hx
  classical
  let rFun : ↥C.U → M := fun x ↦ if x ∈ S then x.1 else retractCollar 1 x
  have hr_mem : ∀ x : ↥C.U, rFun x ∈ C.SigmaBar := by
    intro x
    by_cases hx : x ∈ S
    · simp [rFun, hx]; exact hx
    · simp only [rFun, hx, ↓reduceIte]
      have hxO : x ∈ C.outerHalfCollar := by
        have : x ∈ S ∪ C.outerHalfCollar := by rw [hcov]; trivial
        exact this.resolve_left hx
      obtain ⟨w, hw, hge, hwx⟩ := hxO
      have hinv : C.ψ_inv x.1 = w := by rw [← hwx, C.hψ_left w hw]
      have hval : retractCollar 1 x = C.ψ (((3 / 2 : ℝ) / ‖w‖ : ℝ) • w) := by
        simp [retractCollar, hinv]
      rw [hval]
      have hnorm : ‖((3 / 2 : ℝ) / ‖w‖ : ℝ) • w‖ = 3 / 2 := by
        have hpos : 0 < ‖w‖ := by linarith [hw.1]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']
      have hmem : C.ψ (((3 / 2 : ℝ) / ‖w‖ : ℝ) • w) ∈ C.SigmaBar ∩ C.ψ '' collarAnnulus := by
        rw [C.hψ_inter]
        exact ⟨_, ⟨by rw [hnorm]; norm_num, by rw [hnorm]⟩, rfl⟩
      exact hmem.1
  have hr_cont : Continuous rFun := by
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hS_closed hO_closed
    · exact continuous_subtype_val.continuousOn.congr fun x hx ↦ by simp [rFun, hx]
    · refine (hretract_cont (t := 1) (by norm_num) (by norm_num)).congr fun x hx ↦ ?_
      by_cases hxS : x ∈ S
      · simp [rFun, hxS, hretract_eq_on hxS hx]
      · simp [rFun, hxS]
  let r : C(↥C.U, ↥C.SigmaBar) := ⟨fun x ↦ ⟨rFun x, hr_mem x⟩, hr_cont.subtype_mk _⟩
  let j : C(↥C.SigmaBar, ↥C.U) :=
    ⟨fun x ↦ ⟨x.1, C.hSigma_sub x.2⟩, continuous_subtype_val.subtype_mk _⟩
  let HFun : unitInterval × ↥C.U → M := fun p ↦ if p.2 ∈ S then p.2.1 else retractCollar p.1.1 p.2
  have hH_mem : ∀ p : unitInterval × ↥C.U, HFun p ∈ C.U := by
    intro p
    by_cases hx : p.2 ∈ S
    · simp [HFun, hx, p.2.2]
    · simp only [HFun, hx, ↓reduceIte]
      have hxO : p.2 ∈ C.outerHalfCollar := by
        have : p.2 ∈ S ∪ C.outerHalfCollar := by rw [hcov]; trivial
        exact this.resolve_left hx
      exact C.hψ_maps (hretract_mem_collar p.1.2.1 p.1.2.2 hxO)
  have hH_cont : Continuous HFun := by
    have hcov_prod : (univ ×ˢ S : Set (unitInterval × ↥C.U)) ∪ (univ ×ˢ C.outerHalfCollar) = univ := by
      rw [← prod_union, hcov, univ_prod_univ]
    rw [← continuousOn_univ, ← hcov_prod]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hS_closed) (isClosed_univ.prod hO_closed)
    · exact (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun p hp ↦ by
        simp [HFun, hp.2]
    · refine hretract_cont_prod.congr fun p hp ↦ ?_
      by_cases hxS : p.2 ∈ S
      · simp [HFun, hxS, hretract_eq_on hxS hp.2]
      · simp [HFun, hxS]
  refine ⟨r, j, ?_, ?_⟩
  · refine ⟨(ContinuousMap.Homotopy.mk ⟨fun p ↦ ⟨HFun p, hH_mem p⟩, hH_cont.subtype_mk _⟩ ?_ ?_).symm⟩
    · intro x; apply Subtype.ext
      by_cases hxS : x ∈ S
      · simp [HFun, hxS]
      · simp only [HFun, hxS, ↓reduceIte, retractCollar, Set.Icc.coe_zero, sub_zero, zero_mul, add_zero, one_smul]
        have hxO : x ∈ C.outerHalfCollar := by
          have : x ∈ S ∪ C.outerHalfCollar := by rw [hcov]; trivial
          exact this.resolve_left hxS
        obtain ⟨w, hw, _, hwx⟩ := hxO
        rw [← hwx, C.hψ_left w hw]
        exact hwx
    · intro x; apply Subtype.ext
      simp [HFun, r, j, rFun]
  · have hcomp : r.comp j = ContinuousMap.id ↥C.SigmaBar := by
      refine ContinuousMap.ext fun x ↦ Subtype.ext ?_
      change rFun (j x) = x.1
      have hxS : j x ∈ S := x.2
      simp only [rFun, hxS, ↓reduceIte]; rfl
    rw [hcomp]

/-- The overlap of the two open sheets of `C.doubleSpace` is homeomorphic to `↥collarAnnulus`. -/
noncomputable def doubleInterHomeomorphCollar :
    ↥(range (C.doubleGlueData.toGlueData.ι ⟨false⟩) ∩
      range (C.doubleGlueData.toGlueData.ι ⟨true⟩)) ≃ₜ ↥collarAnnulus := by
  haveI : Nonempty ↥C.U := ⟨⟨C.hSigma_conn.nonempty.some, C.hSigma_sub C.hSigma_conn.nonempty.some_mem⟩⟩
  let ιF : ↥C.U → C.doubleSpace := C.doubleGlueData.toGlueData.ι ⟨false⟩
  let ιT : ↥C.U → C.doubleSpace := C.doubleGlueData.toGlueData.ι ⟨true⟩
  have hopenF : IsOpenEmbedding ιF := C.doubleGlueData.ι_isOpenEmbedding ⟨false⟩
  let eF := hopenF.toOpenPartialHomeomorph ιF
  have htgt : eF.target = range ιF := hopenF.toOpenPartialHomeomorph_target
  have hmem_tgt : ∀ {p : C.doubleSpace}, p ∈ range ιF → p ∈ eF.target := fun hp ↦ by
    rw [htgt]; exact hp
  let invF : C.doubleSpace → ↥C.U := eF.symm
  have hmem_collar : ∀ p : ↥(range ιF ∩ range ιT), invF p.1 ∈ C.collarOpen := fun p ↦ by
    have hpx : ιF (invF p.1) = p.1 := eF.right_inv (hmem_tgt p.2.1)
    obtain ⟨y, hy⟩ := p.2.2
    have hrel : (invF p.1, y) ∈ C.doubleGlueData.chartRel ⟨false⟩ ⟨true⟩ :=
      (C.doubleGlueData.mem_chartRel_iff (p := (invF p.1, y))).2 (hpx.trans hy.symm)
    obtain ⟨z, hz1, -⟩ := C.doubleGlueData.mem_chartRel_iff_exists.1 hrel
    have hzx : (z : ↥(C.doubleVOpen ⟨false⟩ ⟨true⟩)).1 = invF p.1 := hz1
    have hne : (⟨false⟩ : ULift.{u} Bool) ≠ ⟨true⟩ := fun h ↦ Bool.false_ne_true (congrArg ULift.down h)
    have hcol := (z : ↥(C.doubleVOpen ⟨false⟩ ⟨true⟩)).2.resolve_left hne
    rwa [hzx] at hcol
  let e1 : ↥(range ιF ∩ range ιT) ≃ₜ ↥C.collarOpen :=
    { toFun := fun p ↦ ⟨invF p.1, hmem_collar p⟩
      invFun := fun x ↦
        ⟨C.doubleι false x.1, ⟨⟨x.1, rfl⟩, by
          obtain ⟨⟨w, hw⟩, hwx⟩ := x.2
          refine ⟨⟨C.ψ (collarReflect w), C.hψ_maps (collarReflect_mapsTo hw)⟩, ?_⟩
          have h1 : C.doubleι false x.1 = C.doubleι false ⟨C.ψ w, C.hψ_maps hw⟩ :=
            congrArg (C.doubleι false) hwx.symm
          exact (h1.trans (C.doubleι_collarReflect false hw)).symm⟩⟩
      left_inv := fun p ↦ Subtype.ext (eF.right_inv (hmem_tgt p.2.1))
      right_inv := fun x ↦ Subtype.ext (hopenF.injective (eF.right_inv (hmem_tgt ⟨x.1, rfl⟩)))
      continuous_toFun :=
        (eF.symm.continuousOn.comp_continuous continuous_subtype_val fun p ↦ by
          rw [eF.symm_source, htgt]; exact p.2.1).subtype_mk hmem_collar
      continuous_invFun :=
        (hopenF.continuous.comp continuous_subtype_val).subtype_mk _ }
  let e2 : ↥collarAnnulus ≃ₜ ↥C.collarOpen :=
    (Homeomorph.Set.univ ↥collarAnnulus).symm.trans
      ((C.hψ_emb.toIsEmbedding.homeomorphImage (univ : Set ↥collarAnnulus)).trans
        (Homeomorph.setCongr image_univ))
  exact e1.trans e2.symm

/-- `C.doubleSpace` is compact (typeclass instance). -/
instance instCompactSpaceDoubleSpace : CompactSpace C.doubleSpace := C.compactSpace_doubleSpace

/-- `C.doubleSpace` is Hausdorff (typeclass instance). -/
instance instT2SpaceDoubleSpace : T2Space C.doubleSpace := C.t2Space_doubleSpace

/-- `C.doubleSpace` is second-countable (typeclass instance). -/
instance instSecondCountableTopologyDoubleSpace : SecondCountableTopology C.doubleSpace :=
  C.secondCountableTopology_doubleSpace

/-- `C.doubleSpace` is connected (typeclass instance). -/
instance instConnectedSpaceDoubleSpace : ConnectedSpace C.doubleSpace := C.connectedSpace_doubleSpace

/-- `C.doubleSpace` has finite CW type, as a compact boundaryless smooth manifold. -/
instance instFiniteCWTypeDoubleSpace : FiniteCWType C.doubleSpace :=
  FiniteCWType.of_isManifold (I := IP) (M := C.doubleSpace)

/-- **Euler characteristic of the reflection double.** If `C.SigmaBar` has finite CW type and
Euler characteristic `1`, then `C.doubleSpace` has Euler characteristic `2`. -/
theorem eulerChar_doubleSpace [FiniteCWType ↥C.SigmaBar] (hSigma_euler : eulerChar ↥C.SigmaBar = 1) :
    eulerChar C.doubleSpace = 2 := by
  let U₀ : Set C.doubleSpace := range (C.doubleGlueData.toGlueData.ι ⟨false⟩)
  let U₁ : Set C.doubleSpace := range (C.doubleGlueData.toGlueData.ι ⟨true⟩)
  have hU₀ : IsOpen U₀ := (C.doubleGlueData.ι_isOpenEmbedding ⟨false⟩).isOpen_range
  have hU₁ : IsOpen U₁ := (C.doubleGlueData.ι_isOpenEmbedding ⟨true⟩).isOpen_range
  have hcov : U₀ ∪ U₁ = univ := by
    ext p; simp only [mem_union, mem_univ, iff_true, U₀, U₁, mem_range]
    obtain ⟨⟨i⟩, x, rfl⟩ := C.doubleGlueData.ι_jointly_surjective p
    cases i
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨x, rfl⟩
  let eU₀ : ↥U₀ ≃ₜ ↥C.U :=
    (C.doubleGlueData.ι_isOpenEmbedding ⟨false⟩).isEmbedding.toHomeomorph.symm
  let eU₁ : ↥U₁ ≃ₜ ↥C.U :=
    (C.doubleGlueData.ι_isOpenEmbedding ⟨true⟩).isEmbedding.toHomeomorph.symm
  let hU₀_eq : ContinuousMap.HomotopyEquiv ↥U₀ ↥C.SigmaBar :=
    eU₀.toHomotopyEquiv.trans C.uHomotopyEquivSigmaBar
  let hU₁_eq : ContinuousMap.HomotopyEquiv ↥U₁ ↥C.SigmaBar :=
    eU₁.toHomotopyEquiv.trans C.uHomotopyEquivSigmaBar
  have : FiniteCWType ↥U₀ := hU₀_eq.finiteCWType
  have : FiniteCWType ↥U₁ := hU₁_eq.finiteCWType
  let hInter_eq : ContinuousMap.HomotopyEquiv ↥(U₀ ∩ U₁)
      (sphere (0 : EuclideanSpace ℝ (ULift.{u} (Fin 2))) 1) :=
    C.doubleInterHomeomorphCollar.toHomotopyEquiv.trans collarAnnulusHomotopyEquivSphere.{u}
  have : FiniteCWType (sphere (0 : EuclideanSpace ℝ (ULift.{u} (Fin 2))) 1) := by
    have hcard : Fintype.card (ULift.{u} (Fin 2)) = 1 + 1 := by simp
    let := sphereCWComplex hcard
    have := finite_sphereCWComplex hcard
    exact FiniteCWType.of_cwComplex (sphere (0 : EuclideanSpace ℝ (ULift.{u} (Fin 2))) 1)
  have : FiniteCWType ↥(U₀ ∩ U₁) := hInter_eq.finiteCWType
  have hχ_U₀ : eulerChar ↥U₀ = 1 := hU₀_eq.eulerChar_eq.trans hSigma_euler
  have hχ_U₁ : eulerChar ↥U₁ = 1 := hU₁_eq.eulerChar_eq.trans hSigma_euler
  have hχ_inter : eulerChar ↥(U₀ ∩ U₁) = 0 := by
    rw [hInter_eq.eulerChar_eq]
    have hfr : Module.finrank ℝ (EuclideanSpace ℝ (ULift.{u} (Fin 2))) = 1 + 1 := by simp
    rw [eulerChar_sphere hfr]
    norm_num
  have hmv := eulerChar_add_eulerChar_inter_of_union_eq_univ hU₀ hU₁ hcov
  rw [hχ_inter, hχ_U₀, hχ_U₁] at hmv
  linarith

end CollaredRegion

end DoubleEulerChar

/-! ## Section 3: Euclidean model and a symmetric metric flat near the poles -/

section SymmetricMetric

open TauCeti Bundle

/-- The 2-dimensional Euclidean model space `ℝ²` carrying its standard inner product. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

local notation "I2" => 𝓘(ℝ, E2)

/-- The canonical linear equivalence `ℝ × ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def doublePlaneToE2 : Plane ≃L[ℝ] E2 :=
  { toFun := fun p ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.1, p.2]
    invFun := fun v ↦ (v 0, v 1)
    left_inv := fun ⟨x, y⟩ ↦ by simp
    right_inv := fun v ↦ by
      ext i; fin_cases i <;> simp
    map_add' := fun p q ↦ by
      ext i; fin_cases i <;> simp
    map_smul' := fun r p ↦ by
      ext i; fin_cases i <;> simp
    continuous_toFun := by
      have hpi : Continuous (fun p : Plane ↦ (![p.1, p.2] : Fin 2 → ℝ)) :=
        continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_fst
          · exact continuous_snd
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi
    continuous_invFun :=
      ((continuous_apply (0 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).prodMk
        ((continuous_apply (1 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous) }

/-- The reflection double `C.doubleSpace` equipped with the Euclidean `E2` chart atlas so that
`TauCeti.Manifold.SobolevH1`, `Poisson`, and Riemannian PDE tools apply directly. -/
@[ext]
structure DoubleE2 {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] (C : CollaredRegion.{u} M) where
  val : C.doubleSpace

namespace DoubleE2

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [IsManifold IP ∞ M] {C : CollaredRegion.{u} M}

noncomputable instance instTopologicalSpace : TopologicalSpace (DoubleE2 C) :=
  TopologicalSpace.induced val inferInstance

/-- The canonical homeomorphism `DoubleE2 C ≃ₜ C.doubleSpace`. -/
noncomputable def homeomorph : DoubleE2 C ≃ₜ C.doubleSpace where
  toFun := val
  invFun := mk
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

@[simp] theorem homeomorph_apply (p : DoubleE2 C) : homeomorph p = p.val := rfl
@[simp] theorem homeomorph_symm_apply (p : C.doubleSpace) : homeomorph.symm p = ⟨p⟩ := rfl

instance instT2Space : T2Space (DoubleE2 C) :=
  (homeomorph (C := C)).symm.t2Space
instance instCompactSpace : CompactSpace (DoubleE2 C) :=
  (homeomorph (C := C)).symm.compactSpace
instance instConnectedSpace : ConnectedSpace (DoubleE2 C) :=
  (homeomorph (C := C)).symm.surjective.connectedSpace (homeomorph (C := C)).symm.continuous
instance instSecondCountableTopology : SecondCountableTopology (DoubleE2 C) :=
  (homeomorph (C := C)).isEmbedding.secondCountableTopology
instance instFiniteCWType : FiniteCWType (DoubleE2 C) :=
  (homeomorph (C := C)).finiteCWType

theorem eulerChar_eq [FiniteCWType ↥C.SigmaBar] (hSigma_euler : eulerChar ↥C.SigmaBar = 1) :
    eulerChar (DoubleE2 C) = 2 :=
  (homeomorph (C := C)).eulerChar_eq.trans (C.eulerChar_doubleSpace hSigma_euler)

/-- The `E2` chart obtained by precomposing with `homeomorph` and postcomposing with `doublePlaneToE2`. -/
noncomputable def toE2Chart (e : OpenPartialHomeomorph C.doubleSpace Plane) :
    OpenPartialHomeomorph (DoubleE2 C) E2 :=
  ((homeomorph (C := C)).toOpenPartialHomeomorph.trans e).trans
    doublePlaneToE2.toHomeomorph.toOpenPartialHomeomorph

noncomputable instance instChartedSpace : ChartedSpace E2 (DoubleE2 C) where
  atlas := toE2Chart '' atlas Plane C.doubleSpace
  chartAt p := toE2Chart (chartAt Plane p.val)
  mem_chart_source p := by
    simp only [toE2Chart, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      mem_inter_iff, mem_univ, true_and, mem_preimage, and_true]
    exact mem_chart_source Plane p.val
  chart_mem_atlas p := ⟨chartAt Plane p.val, chart_mem_atlas Plane p.val, rfl⟩

instance instIsManifold : IsManifold I2 ∞ (DoubleE2 C) where
  compatible := by
    rintro e₁' e₂' ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩
    have hmem : ∀ (a b : OpenPartialHomeomorph C.doubleSpace Plane),
        a ∈ atlas Plane C.doubleSpace → b ∈ atlas Plane C.doubleSpace →
        (toE2Chart a).symm.trans (toE2Chart b) ∈ contDiffGroupoid ∞ I2 := fun a b ha hb ↦ by
      have hab : a.symm.trans b ∈ contDiffGroupoid ∞ IP :=
        StructureGroupoid.compatible (contDiffGroupoid ∞ IP) ha hb
      have hcd : ∀ (f g : OpenPartialHomeomorph C.doubleSpace Plane),
          ContDiffOn ℝ ∞ (f.symm.trans g) (f.symm.trans g).source →
          ContDiffOn ℝ ∞ (𝓘(ℝ, E2) ∘ ((toE2Chart f).symm.trans (toE2Chart g)) ∘ 𝓘(ℝ, E2).symm)
            (𝓘(ℝ, E2).symm ⁻¹' ((toE2Chart f).symm.trans (toE2Chart g)).source ∩ range 𝓘(ℝ, E2)) :=
        fun f g hfg ↦ by
        have hfun : (𝓘(ℝ, E2) ∘ ((toE2Chart f).symm.trans (toE2Chart g)) ∘ 𝓘(ℝ, E2).symm) =
            fun y : E2 ↦ doublePlaneToE2 ((f.symm.trans g) (doublePlaneToE2.symm y)) := rfl
        have hmaps : MapsTo doublePlaneToE2.symm
            (𝓘(ℝ, E2).symm ⁻¹' ((toE2Chart f).symm.trans (toE2Chart g)).source ∩ range 𝓘(ℝ, E2))
            (f.symm.trans g).source := fun y hy ↦ by
          simpa [toE2Chart, OpenPartialHomeomorph.trans_source] using hy.1
        rw [hfun]
        exact doublePlaneToE2.contDiff.contDiffOn.comp
          (hfg.comp doublePlaneToE2.symm.contDiff.contDiffOn hmaps) (mapsTo_univ _ _)
      change (ContDiffOn ℝ ∞ _ _ ∧ _)
      exact ⟨hcd a b (by simpa [contDiffGroupoid, contDiffPregroupoid] using hab.1),
        hcd b a (by simpa [contDiffGroupoid, contDiffPregroupoid] using hab.2)⟩
    exact hmem e₁ e₂ he₁ he₂

/-- Smoothness of a map between `DoubleE2 C` and `DoubleE2 C` matches smoothness on
`C.doubleSpace`. -/
theorem contMDiff_lift {f : C.doubleSpace → C.doubleSpace} (hf : ContMDiff IP IP ∞ f) :
    ContMDiff I2 I2 ∞ (fun p : DoubleE2 C ↦ (⟨f p.val⟩ : DoubleE2 C)) := by
  intro p
  have hfp := hf p.val
  rw [contMDiffAt_iff] at hfp ⊢
  refine ⟨(DoubleE2.homeomorph.symm.continuous.comp
      (hf.continuous.comp DoubleE2.homeomorph.continuous)).continuousAt, ?_⟩
  have hfun : (extChartAt I2 ⟨f p.val⟩ ∘ (fun q : DoubleE2 C ↦ (⟨f q.val⟩ : DoubleE2 C)) ∘
      (extChartAt I2 p).symm) =
      fun y : E2 ↦ doublePlaneToE2 ((extChartAt IP (f p.val) ∘ f ∘ (extChartAt IP p.val).symm)
        (doublePlaneToE2.symm y)) := rfl
  rw [hfun]
  have hbase : ContDiffAt ℝ ∞ (extChartAt IP (f p.val) ∘ f ∘ (extChartAt IP p.val).symm)
      (extChartAt IP p.val p.val) := by
    have h2 := hfp.2
    rw [show range (IP : Plane → Plane) = univ from range_id, contDiffWithinAt_univ] at h2
    exact h2
  have hpt : doublePlaneToE2.symm (extChartAt I2 p p) = extChartAt IP p.val p.val := by
    change doublePlaneToE2.symm (doublePlaneToE2 (chartAt Plane p.val p.val)) = chartAt Plane p.val p.val
    exact doublePlaneToE2.symm_apply_apply _
  have hcomp : ContDiffAt ℝ ∞
      (fun y : E2 ↦ doublePlaneToE2 ((extChartAt IP (f p.val) ∘ f ∘ (extChartAt IP p.val).symm)
        (doublePlaneToE2.symm y)))
      (extChartAt I2 p p) :=
    doublePlaneToE2.contDiff.contDiffAt.comp _ ((hpt ▸ hbase).comp _ doublePlaneToE2.symm.contDiff.contDiffAt)
  exact hcomp.contDiffWithinAt

/-- The smooth sheet-swapping involution `τ` on `DoubleE2 C`. -/
noncomputable def swap : DoubleE2 C ≃ₘ⟮I2, I2⟯ DoubleE2 C where
  toFun p := ⟨C.doubleSwap p.val⟩
  invFun p := ⟨C.doubleSwap p.val⟩
  left_inv p := by ext; exact C.doubleSwap_involutive p.val
  right_inv p := by ext; exact C.doubleSwap_involutive p.val
  contMDiff_toFun := contMDiff_lift C.doubleSwap.contMDiff
  contMDiff_invFun := contMDiff_lift C.doubleSwap.contMDiff

@[simp] theorem swap_val (p : DoubleE2 C) : (swap p).val = C.doubleSwap p.val := rfl

theorem swap_involutive : Involutive (swap (C := C)) := fun p ↦ by
  ext; exact C.doubleSwap_involutive p.val

end DoubleE2

namespace CollaredRegion

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [IsManifold IP ∞ M] (C : CollaredRegion.{u} M)

/-- `C.SigmaBar` cannot be contained in the open collar `C.ψ '' collarAnnulus`, since
`{1 < ‖w‖ ≤ 3 / 2}` is not compact. -/
theorem exists_sigmaBar_not_mem_collar :
    ∃ x₀ ∈ C.SigmaBar, x₀ ∉ C.ψ '' collarAnnulus := by
  by_contra h
  push Not at h
  have hsub : C.SigmaBar = C.ψ '' {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ ≤ 3 / 2} := by
    rw [← C.hψ_inter]
    exact (inter_eq_left.2 h).symm
  have hpre : C.ψ_inv '' C.SigmaBar = {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ ≤ 3 / 2} := by
    rw [hsub, ← image_comp]
    ext w; constructor
    · rintro ⟨w', hw', rfl⟩
      have hw'_ann : w' ∈ collarAnnulus := ⟨hw'.1, by linarith [hw'.2]⟩
      simpa [C.hψ_left w' hw'_ann] using hw'
    · intro hw
      have hw_ann : w ∈ collarAnnulus := ⟨hw.1, by linarith [hw.2]⟩
      exact ⟨w, hw, C.hψ_left w hw_ann⟩
  have hcomp : IsCompact ({w : ℂ | 1 < ‖w‖ ∧ ‖w‖ ≤ 3 / 2} : Set ℂ) := by
    rw [← hpre]
    have hcont : ContinuousOn C.ψ_inv C.SigmaBar :=
      C.hψ_inv_smooth.continuousOn.mono h
    exact C.hSigma_compact.image_of_continuousOn hcont
  have hclosed : IsClosed ({w : ℂ | 1 < ‖w‖ ∧ ‖w‖ ≤ 3 / 2} : Set ℂ) := hcomp.isClosed
  let seq : ℕ → ℂ := fun n ↦ ((1 + 1 / ((n : ℝ) + 2)) : ℝ)
  have hmem : ∀ n : ℕ, seq n ∈ ({w : ℂ | 1 < ‖w‖ ∧ ‖w‖ ≤ 3 / 2} : Set ℂ) := fun n ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hnn : (0 : ℝ) ≤ 1 + 1 / ((n : ℝ) + 2) := by positivity
    have hn : ‖seq n‖ = 1 + 1 / ((n : ℝ) + 2) := by
      dsimp only [seq]
      rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [mem_ofPred_eq, hn]
    constructor <;> linarith [show 0 < 1 / ((n : ℝ) + 2) by positivity]
  have htend : Tendsto seq atTop (𝓝 (1 : ℂ)) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hreal : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal)
  have h1 : (1 : ℂ) ∈ ({w : ℂ | 1 < ‖w‖ ∧ ‖w‖ ≤ 3 / 2} : Set ℂ) :=
    hclosed.mem_of_tendsto htend (Eventually.of_forall hmem)
  norm_num at h1

/-- Data for a pair of antipodal poles `x_+, x_- = τ x_+` with disjoint smooth coordinate discs
on which a `τ`-invariant smooth Riemannian metric is identically flat Euclidean `|dz|²`. -/
structure SymmetricFlatMetricData where
  xPos : DoubleE2 C
  xNeg : DoubleE2 C
  hx_swap : DoubleE2.swap xPos = xNeg
  hxPos_not_collar : ∀ (w : ℂ) (hw : w ∈ collarAnnulus),
    xPos.val ≠ C.doubleι false ⟨C.ψ w, C.hψ_maps hw⟩
  hxPos_mem_sigma : ∃ (x₀ : M) (hx₀ : x₀ ∈ C.SigmaBar),
    xPos.val = C.doubleι false ⟨x₀, C.hSigma_sub hx₀⟩
  VPos : Set (DoubleE2 C)
  hVPos_open : IsOpen VPos
  hxPos_mem : xPos ∈ VPos
  hV_disjoint : Disjoint VPos (DoubleE2.swap '' VPos)
  zPos : PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞
  hzPos_source : zPos.source = VPos
  hzPos_target : zPos.target = ball (0 : E2) 2
  hzPos_center : zPos xPos = 0
  metric : ContMDiffRiemannianMetric I2 ∞ E2 (fun x : DoubleE2 C ↦ TangentSpace I2 x)
  hmetric_swap : ∀ (x : DoubleE2 C) (v w : TangentSpace I2 x),
    metric.inner (DoubleE2.swap x) (mfderiv I2 I2 DoubleE2.swap x v)
      (mfderiv I2 I2 DoubleE2.swap x w) = metric.inner x v w
  hmetric_flat_pos : ∀ x ∈ zPos.source, zPos x ∈ closedBall (0 : E2) 1 →
    ∀ (v w : TangentSpace I2 x),
      metric.inner x v w = inner ℝ (mfderiv I2 I2 zPos x v) (mfderiv I2 I2 zPos x w)

/-- Inline pullback regularity for a smooth field of bilinear forms along a smooth map. -/
private theorem contMDiffAt_bilinearForm_pullback_local
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace E2 X] [IsManifold I2 ∞ X]
    [TopologicalSpace Y] [ChartedSpace E2 Y] [IsManifold I2 ∞ Y]
    {b : ∀ y : Y, TangentSpace I2 y →L[ℝ] TangentSpace I2 y →L[ℝ] ℝ} {f : X → Y} {x₀ : X}
    (hb : ContMDiffAt I2 (ModelWithCorners.prod I2 𝓘(ℝ, E2 →L[ℝ] E2 →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E2 →L[ℝ] E2 →L[ℝ] ℝ)
        (E := fun y : Y ↦ TangentSpace I2 y →L[ℝ] TangentSpace I2 y →L[ℝ] ℝ) y (b y)) (f x₀))
    (hf : ContMDiffAt I2 I2 ∞ f x₀) :
    ContMDiffAt I2 (ModelWithCorners.prod I2 𝓘(ℝ, E2 →L[ℝ] E2 →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E2 →L[ℝ] E2 →L[ℝ] ℝ)
        (E := fun x : X ↦ TangentSpace I2 x →L[ℝ] TangentSpace I2 x →L[ℝ] ℝ) x
        ((ContinuousLinearMap.precomp ℝ (mfderiv I2 I2 f x)).comp
          ((b (f x)).comp (mfderiv I2 I2 f x)))) x₀ := by
  let _ : ∀ y : Y, ContinuousAdd (TangentSpace I2 y →L[ℝ] ℝ) := fun _ ↦ inferInstance
  let _ : ∀ x : X, ContinuousAdd (TangentSpace I2 x →L[ℝ] ℝ) := fun _ ↦ inferInstance
  rw [contMDiffAt_section_iff x₀]
  have hB : ContMDiffAt I2 𝓘(ℝ, E2 →L[ℝ] E2 →L[ℝ] ℝ) ∞
      (fun x : X ↦ ((trivializationAt (E2 →L[ℝ] E2 →L[ℝ] ℝ)
        (fun y : Y ↦ TangentSpace I2 y →L[ℝ] TangentSpace I2 y →L[ℝ] ℝ) (f x₀))
        ⟨f x, b (f x)⟩).2) x₀ :=
    ((contMDiffAt_section_iff (f x₀)).1 hb).comp x₀ hf
  have hL : ContMDiffAt I2 𝓘(ℝ, E2 →L[ℝ] E2) ∞
      (inTangentCoordinates I2 I2 id f (fun x ↦ mfderiv I2 I2 f x) x₀) x₀ :=
    hf.mfderiv_const le_rfl
  let pullMap : (E2 →L[ℝ] E2 →L[ℝ] ℝ) × (E2 →L[ℝ] E2) → (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
    fun p ↦ ((ContinuousLinearMap.compL ℝ E2 E2 ℝ).flip p.2).comp (p.1.comp p.2)
  have hpull_sm : ContDiff ℝ ∞ pullMap := by
    have h1 : ContDiff ℝ ∞ (fun p : (E2 →L[ℝ] E2 →L[ℝ] ℝ) × (E2 →L[ℝ] E2) ↦ p.1.comp p.2) :=
      contDiff_fst.clm_comp contDiff_snd
    have h2 : ContDiff ℝ ∞ (fun p : (E2 →L[ℝ] E2 →L[ℝ] ℝ) × (E2 →L[ℝ] E2) ↦
        (ContinuousLinearMap.compL ℝ E2 E2 ℝ).flip p.2) :=
      contDiff_clm_apply_iff.mpr fun φ ↦ contDiff_const.clm_comp contDiff_snd
    exact h2.clm_comp h1
  have hcomp_sm : ContMDiffAt I2 𝓘(ℝ, E2 →L[ℝ] E2 →L[ℝ] ℝ) ∞
      (fun x : X ↦ pullMap
        (((trivializationAt (E2 →L[ℝ] E2 →L[ℝ] ℝ)
          (fun y : Y ↦ TangentSpace I2 y →L[ℝ] TangentSpace I2 y →L[ℝ] ℝ) (f x₀))
          ⟨f x, b (f x)⟩).2,
         inTangentCoordinates I2 I2 id f (fun x ↦ mfderiv I2 I2 f x) x₀ x)) x₀ :=
    hpull_sm.contMDiff.contMDiffAt.comp x₀ (hB.prodMk_space hL)
  refine hcomp_sm.congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ y : X in 𝓝 x₀, y ∈ (trivializationAt E2 (TangentSpace I2) x₀).baseSet :=
    (trivializationAt E2 (TangentSpace I2) x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E2 (TangentSpace I2) x₀)
  have h2 : ∀ᶠ y : X in 𝓝 x₀, f y ∈ (trivializationAt E2 (TangentSpace I2) (f x₀)).baseSet :=
    hf.continuousAt.preimage_mem_nhds
      ((trivializationAt E2 (TangentSpace I2) (f x₀)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E2 (TangentSpace I2) (f x₀)))
  filter_upwards [h1, h2] with y hy hfy
  ext v w
  have hyhom : y ∈ (trivializationAt (E2 →L[ℝ] ℝ)
      (fun x : X ↦ TangentSpace I2 x →L[ℝ] ℝ) x₀).baseSet := by
    simpa [hom_trivializationAt_baseSet] using hy
  have hfyhom : f y ∈ (trivializationAt (E2 →L[ℝ] ℝ)
      (fun z : Y ↦ TangentSpace I2 z →L[ℝ] ℝ) (f x₀)).baseSet := by
    simpa [hom_trivializationAt_baseSet] using hfy
  simp only [pullMap, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    inTangentCoordinates, Function.comp_apply, ContinuousLinearMap.coe_comp,
    Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
    hyhom, hfyhom, ite_true, Trivial.fiberBundle_trivializationAt',
    Trivial.trivialization_baseSet, Set.mem_univ, Trivial.trivialization_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.precomp_apply, ite_eq_left hfy, id_eq]
  have key (u : TangentSpace I2 (f y)) :
      (trivializationAt E2 (TangentSpace I2) (f x₀)).symmL ℝ (f y)
        ((trivializationAt E2 (TangentSpace I2) (f x₀)) ⟨f y, u⟩).2 = u := by
    rw [Trivialization.symmL_apply _ hfy]
    exact Trivialization.symm_apply_apply_mk _ hfy u
  rw [key, key]

/-- Existence of a `τ`-invariant smooth Riemannian metric on `DoubleE2 C` that is identically
Euclidean `|dz|²` on unit closed coordinate balls around a pair of antipodal poles `x_+, x_-`. -/
theorem exists_symmetricFlatMetricData : Nonempty (C.SymmetricFlatMetricData) := by
  obtain ⟨x₀, hx₀_sig, hx₀_not_col⟩ := C.exists_sigmaBar_not_mem_collar
  let xPos : DoubleE2 C := ⟨C.doubleι false ⟨x₀, C.hSigma_sub hx₀_sig⟩⟩
  let xNeg : DoubleE2 C := DoubleE2.swap xPos
  have hxPos_not_col : ∀ (w : ℂ) (hw : w ∈ collarAnnulus),
      xPos.val ≠ C.doubleι false ⟨C.ψ w, C.hψ_maps hw⟩ := by
    intro w hw heq
    have h := (C.doubleGlueData.ι_isOpenEmbedding ⟨false⟩).injective heq
    exact hx₀_not_col ⟨w, hw, (congrArg Subtype.val h).symm⟩
  -- Open neighborhood `WPos` of `xPos` disjoint from `swap '' WPos`.
  let F₅₄ : Set ↥C.U := {x : ↥C.U | ∃ w ∈ collarAnnulus, 5 / 4 ≤ ‖w‖ ∧ C.ψ w = x.1}
  have hF₅₄_cl : IsClosed F₅₄ := C.isClosed_outerCollar (by norm_num) (by norm_num)
  let WPos : Set (DoubleE2 C) := {p : DoubleE2 C | p.val ∈ C.doubleι false '' F₅₄ᶜ}
  have hWPos_open : IsOpen WPos :=
    ((C.doubleGlueData.ι_isOpenEmbedding ⟨false⟩).isOpenMap _ hF₅₄_cl.isOpen_compl).preimage
      DoubleE2.homeomorph.continuous
  have hxPos_WPos : xPos ∈ WPos := by
    refine ⟨⟨x₀, C.hSigma_sub hx₀_sig⟩, ?_, rfl⟩
    rintro ⟨w, hw, -, hwx⟩
    exact hx₀_not_col ⟨w, hw, hwx⟩
  have hWPos_disj : Disjoint WPos (DoubleE2.swap '' WPos) := by
    rw [disjoint_left]
    rintro p ⟨a, ha, hpa⟩ ⟨q, ⟨b, hb, hqb⟩, hqp⟩
    have heq : C.doubleι false a = C.doubleι true b := by
      calc C.doubleι false a = p.val := hpa
        _ = (DoubleE2.swap q).val := congrArg DoubleE2.val hqp.symm
        _ = C.doubleSwap q.val := rfl
        _ = C.doubleSwap (C.doubleι false b) := congrArg C.doubleSwap hqb.symm
        _ = C.doubleι true b := C.doubleSwap_ι false b
    have hrel : (a, b) ∈ C.doubleGlueData.chartRel ⟨false⟩ ⟨true⟩ :=
      (C.doubleGlueData.mem_chartRel_iff (p := (a, b))).2 heq
    obtain ⟨z, hz1, hz2⟩ := C.doubleGlueData.mem_chartRel_iff_exists.1 hrel
    let z' : ↥(C.doubleVOpen ⟨false⟩ ⟨true⟩) := z
    have hne : (⟨false⟩ : ULift.{u} Bool) ≠ ⟨true⟩ := fun h ↦ Bool.false_ne_true (congrArg ULift.down h)
    obtain ⟨⟨w, hw⟩, hwx⟩ := z'.2.resolve_left hne
    have hza : z'.1 = a := hz1
    have hwa : C.ψ w = a.1 := congrArg Subtype.val (hwx.trans hza)
    have hwb : C.ψ (collarReflect w) = b.1 := by
      have h1 : (C.collarInvolution ⟨z'.1, z'.2.resolve_left hne⟩).1 = b :=
        (C.doubleGlueData_t_val_ne hne z').symm.trans hz2
      have hz_eq : (⟨z'.1, z'.2.resolve_left hne⟩ : ↥C.collarOpen) =
          ⟨⟨C.ψ w, C.hψ_maps hw⟩, ⟨⟨w, hw⟩, rfl⟩⟩ := Subtype.ext hwx.symm
      rw [hz_eq, C.collarInvolution_apply_ψ hw] at h1
      exact congrArg Subtype.val h1
    have hlt1 : ‖w‖ < 5 / 4 := by
      by_contra! hge; exact ha ⟨w, hw, hge, hwa⟩
    have hlt2 : ‖collarReflect w‖ < 5 / 4 := by
      by_contra! hge; exact hb ⟨collarReflect w, collarReflect_mapsTo hw, hge, hwb⟩
    rw [norm_collarReflect, div_lt_iff₀ (by linarith [hw.1] : (0 : ℝ) < ‖w‖)] at hlt2
    linarith
  -- Shrink and rescale `chartAt E2 xPos` to a `PartialDiffeomorph` onto `ball 0 2`.
  let e₀ := chartAt E2 xPos
  let c₀ : E2 := e₀ xPos
  have hopen_pre : IsOpen (e₀.target ∩ e₀.symm ⁻¹' WPos) :=
    e₀.open_target.inter (e₀.symm.continuousOn.isOpen_inter_preimage e₀.open_target hWPos_open)
      |> fun h ↦ by simpa [inter_assoc] using h
  have hc₀_mem : c₀ ∈ e₀.target ∩ e₀.symm ⁻¹' WPos :=
    ⟨e₀.map_source (mem_chart_source E2 xPos), by
      show e₀.symm (e₀ xPos) ∈ WPos
      rw [e₀.left_inv (mem_chart_source E2 xPos)]
      exact hxPos_WPos⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hopen_pre c₀ hc₀_mem
  let s : ℝ := 2 / r
  have hs_pos : 0 < s := by positivity
  let aff : E2 ≃ₘ⟮I2, I2⟯ E2 :=
    { toFun := fun y ↦ s • (y - c₀)
      invFun := fun z ↦ s⁻¹ • z + c₀
      left_inv := fun y ↦ by simp [smul_smul, hs_pos.ne']
      right_inv := fun z ↦ by simp [smul_smul, hs_pos.ne']
      contMDiff_toFun := ((contDiff_id.sub contDiff_const).const_smul s).contMDiff
      contMDiff_invFun := ((contDiff_id.const_smul s⁻¹).add contDiff_const).contMDiff }
  let zFull : PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞ :=
    { toPartialEquiv := (e₀.trans aff.toHomeomorph.toOpenPartialHomeomorph).toPartialEquiv
      open_source := (e₀.trans aff.toHomeomorph.toOpenPartialHomeomorph).open_source
      open_target := (e₀.trans aff.toHomeomorph.toOpenPartialHomeomorph).open_target
      contMDiffOn_toFun := by
        intro p hp
        have hp0 : p ∈ e₀.source := by simpa [OpenPartialHomeomorph.trans_source] using hp
        exact (aff.contMDiff.contMDiffAt.comp p
          ((contMDiffOn_chart (I := I2) (n := ∞) (x := xPos)).contMDiffAt
            (e₀.open_source.mem_nhds hp0))).contMDiffWithinAt
      contMDiffOn_invFun := by
        intro z hz
        have hz0 : aff.symm z ∈ e₀.target := by
          simpa [OpenPartialHomeomorph.trans_target] using hz
        exact (((contMDiffOn_chart_symm (I := I2) (n := ∞) (x := xPos)).contMDiffAt
          (e₀.open_target.mem_nhds hz0)).comp z
          aff.symm.contMDiff.contMDiffAt).contMDiffWithinAt }
  have hzPos_src_open : IsOpen (zFull.source ∩ zFull ⁻¹' ball (0 : E2) 2) :=
    zFull.open_source.inter (zFull.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
      zFull.open_source isOpen_ball) |> fun h ↦ by simpa [inter_assoc] using h
  let zPos : PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞ :=
    { toPartialEquiv := zFull.toOpenPartialHomeomorph.restrOpen (zFull.source ∩ zFull ⁻¹' ball (0 : E2) 2)
        hzPos_src_open |>.toPartialEquiv
      open_source := (zFull.toOpenPartialHomeomorph.restrOpen _ hzPos_src_open).open_source
      open_target := (zFull.toOpenPartialHomeomorph.restrOpen _ hzPos_src_open).open_target
      contMDiffOn_toFun := zFull.contMDiffOn_toFun.mono fun p hp ↦ hp.1
      contMDiffOn_invFun := zFull.contMDiffOn_invFun.mono fun z hz ↦ hz.1 }
  have hzPos_apply : ∀ p, zPos p = s • (e₀ p - c₀) := fun _ ↦ rfl
  have hzPos_symm_apply : ∀ z, zPos.symm z = e₀.symm (s⁻¹ • z + c₀) := fun _ ↦ rfl
  have hzPos_tgt : zPos.target = ball (0 : E2) 2 := by
    ext z; constructor
    · intro hz
      have hsrc : zPos.symm z ∈ zPos.source := zPos.map_target hz
      have hmem : zPos (zPos.symm z) ∈ ball (0 : E2) 2 := hsrc.2.2
      rwa [show zPos (zPos.symm z) = z from zPos.right_inv hz] at hmem
    · intro hz
      have hdist : dist (aff.symm z) c₀ < r := by
        rw [dist_eq_norm]
        change ‖(s⁻¹ • z + c₀) - c₀‖ < r
        rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
        have hz' : ‖z‖ < 2 := by simpa [mem_ball, dist_zero_right] using hz
        dsimp only [s]
        rw [inv_div]
        calc (r / 2) * ‖z‖ < (r / 2) * 2 := by nlinarith
          _ = r := by ring
      have hmem0 := hr_sub hdist
      have hzf_tgt : z ∈ zFull.target := by
        simpa [zFull, OpenPartialHomeomorph.trans_target] using hmem0.1
      refine ⟨hzf_tgt, ?_, ?_⟩
      · exact zFull.map_target hzf_tgt
      · show zFull (zFull.symm z) ∈ ball (0 : E2) 2
        rw [show zFull (zFull.symm z) = z from zFull.right_inv hzf_tgt]; exact hz
  have hzPos_sub_W : zPos.source ⊆ WPos := by
    intro p hp
    have hz_ball : zPos p ∈ ball (0 : E2) 2 := hp.2.2
    have hp_e₀ : p ∈ e₀.source := hp.1.1
    have hdist : dist (e₀ p) c₀ < r := by
      have hz' : ‖s • (e₀ p - c₀)‖ < 2 := by
        simpa [hzPos_apply, mem_ball, dist_zero_right] using hz_ball
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le] at hz'
      rw [dist_eq_norm]
      dsimp only [s] at hz'
      have := (div_mul_eq_mul_div 2 r ‖e₀ p - c₀‖).symm ▸ hz'
      have h2 : 2 * ‖e₀ p - c₀‖ < 2 * r := (div_lt_iff₀ hr_pos).mp this
      linarith
    have hmem0 := hr_sub hdist
    have hleft : e₀.symm (e₀ p) = p := e₀.left_inv hp_e₀
    exact hleft ▸ hmem0.2
  have hzPos_center : zPos xPos = 0 := by
    rw [hzPos_apply]; simp [c₀]
  have hxPos_mem : xPos ∈ zPos.source :=
    ⟨⟨mem_chart_source E2 xPos, trivial⟩, ⟨mem_chart_source E2 xPos, trivial⟩, by
      show s • (e₀ xPos - c₀) ∈ ball (0 : E2) 2; simp [c₀]⟩
  -- Build a smooth metric equal to `zPos^* g_Eucl` on `APos` and `(zPos ∘ swap)^* g_Eucl` on `ANeg`.
  let VPos := zPos.source
  let VNeg := DoubleE2.swap '' VPos
  have hVPos_open : IsOpen VPos := zPos.open_source
  have hVNeg_open : IsOpen VNeg := DoubleE2.swap.toHomeomorph.isOpenMap _ hVPos_open
  have hV_disj : Disjoint VPos VNeg :=
    hWPos_disj.mono hzPos_sub_W (image_mono hzPos_sub_W)
  let APos : Set (DoubleE2 C) := VPos ∩ zPos ⁻¹' closedBall (0 : E2) 1
  let ANeg : Set (DoubleE2 C) := DoubleE2.swap '' APos
  have hAPos_closed : IsClosed APos := by
    have heq : APos = zPos.symm '' closedBall (0 : E2) 1 := by
      ext p; constructor
      · rintro ⟨hp, hz⟩
        exact ⟨zPos p, hz, zPos.left_inv hp⟩
      · rintro ⟨z, hz, rfl⟩
        have hzt : z ∈ zPos.target := by
          rw [hzPos_tgt]; exact closedBall_subset_ball (by norm_num) hz
        refine ⟨zPos.map_target hzt, ?_⟩
        show zPos (zPos.symm z) ∈ closedBall (0 : E2) 1
        rwa [show zPos (zPos.symm z) = z from zPos.right_inv hzt]
    rw [heq]
    have hcomp : IsCompact (zPos.symm '' closedBall (0 : E2) 1) :=
      (isCompact_closedBall (0 : E2) 1).image_of_continuousOn
        (zPos.toOpenPartialHomeomorph.symm.continuousOn.mono fun z hz ↦ by
          change z ∈ zPos.target
          rw [hzPos_tgt]
          exact closedBall_subset_ball (by norm_num) hz)
    exact hcomp.isClosed
  have hANeg_closed : IsClosed ANeg :=
    DoubleE2.swap.toHomeomorph.isClosedMap _ hAPos_closed
  let βPos (b : DoubleE2 C) : TangentSpace I2 b →L[ℝ] TangentSpace I2 b →L[ℝ] ℝ :=
    (ContinuousLinearMap.precomp ℝ (mfderiv I2 I2 zPos b)).comp
      ((innerSL ℝ).comp (mfderiv I2 I2 zPos b))
  let zNegFun : DoubleE2 C → E2 := zPos ∘ DoubleE2.swap
  let βNeg (b : DoubleE2 C) : TangentSpace I2 b →L[ℝ] TangentSpace I2 b →L[ℝ] ℝ :=
    (ContinuousLinearMap.precomp ℝ (mfderiv I2 I2 zNegFun b)).comp
      ((innerSL ℝ).comp (mfderiv I2 I2 zNegFun b))
  have hinner_const : ∀ y : E2, ContMDiffAt I2 (ModelWithCorners.prod I2 𝓘(ℝ, E2 →L[ℝ] E2 →L[ℝ] ℝ)) ∞
      (fun z : E2 ↦ TotalSpace.mk' (E2 →L[ℝ] E2 →L[ℝ] ℝ)
        (E := fun z : E2 ↦ TangentSpace I2 z →L[ℝ] TangentSpace I2 z →L[ℝ] ℝ)
        z (innerSL ℝ)) y := fun y ↦ by
    let _ : ∀ z : E2, ContinuousAdd (TangentSpace I2 z →L[ℝ] ℝ) := fun _ ↦ inferInstance
    rw [contMDiffAt_section_iff y]
    let innerBilin : E2 →L[ℝ] E2 →L[ℝ] ℝ := innerSL ℝ
    refine (contMDiffAt_const (I := I2) (I' := 𝓘(ℝ, E2 →L[ℝ] E2 →L[ℝ] ℝ))
      (c := innerBilin)).congr_of_eventuallyEq ?_
    refine Eventually.of_forall fun z ↦ ?_
    ext v w
    simp [innerBilin, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
      Trivial.fiberBundle_trivializationAt', Trivial.trivialization_baseSet]
    change (innerSL ℝ ((1 : E2 →L[ℝ] E2) v)) ((1 : E2 →L[ℝ] E2) w) = (innerSL ℝ v) w
    simp [ContinuousLinearMap.one_def]
  have hβPos_sm : ContMDiffOn I2 (ModelWithCorners.prod I2 𝓘(ℝ, E2 →L[ℝ] E2 →L[ℝ] ℝ)) ∞
      (fun b ↦ TotalSpace.mk' (E2 →L[ℝ] E2 →L[ℝ] ℝ) b (βPos b)) VPos := fun b hb ↦
    (contMDiffAt_bilinearForm_pullback_local (hinner_const (zPos b))
      (zPos.contMDiffOn_toFun.contMDiffAt (hVPos_open.mem_nhds hb))).contMDiffWithinAt
  have hβNeg_sm : ContMDiffOn I2 (ModelWithCorners.prod I2 𝓘(ℝ, E2 →L[ℝ] E2 →L[ℝ] ℝ)) ∞
      (fun b ↦ TotalSpace.mk' (E2 →L[ℝ] E2 →L[ℝ] ℝ) b (βNeg b)) VNeg := fun b hb ↦ by
    have hswap_b : DoubleE2.swap b ∈ VPos := by
      obtain ⟨a, ha, rfl⟩ := hb
      rwa [DoubleE2.swap_involutive a]
    have hf_at : ContMDiffAt I2 I2 ∞ zNegFun b :=
      (zPos.contMDiffOn_toFun.contMDiffAt (hVPos_open.mem_nhds hswap_b)).comp b
        DoubleE2.swap.contMDiff.contMDiffAt
    exact (contMDiffAt_bilinearForm_pullback_local (hinner_const (zNegFun b)) hf_at).contMDiffWithinAt
  have hβPos_pos : ∀ b ∈ VPos, ∀ v : TangentSpace I2 b, v ≠ 0 → 0 < βPos b v v := by
    intro b hb v hv
    change 0 < inner ℝ (mfderiv I2 I2 zPos b v) (mfderiv I2 I2 zPos b v)
    refine real_inner_self_pos.mpr fun h0 ↦ hv ?_
    have hcomp := mfderiv_comp b
      ((zPos.contMDiffOn_invFun.contMDiffAt
        (zPos.open_target.mem_nhds (zPos.map_source hb))).mdifferentiableAt (by simp))
      ((zPos.contMDiffOn_toFun.contMDiffAt (hVPos_open.mem_nhds hb)).mdifferentiableAt (by simp))
    have heq : (zPos.symm ∘ zPos : DoubleE2 C → DoubleE2 C) =ᶠ[𝓝 b] id := by
      filter_upwards [hVPos_open.mem_nhds hb] with y hy
      exact zPos.left_inv hy
    have hderiv := congrArg (fun L ↦ L v) (heq.mfderiv_eq.symm.trans hcomp)
    have hzero : (mfderiv I2 I2 zPos.invFun (zPos b)).comp (mfderiv I2 I2 zPos b) v = 0 := by
      change mfderiv I2 I2 zPos.invFun (zPos b) (mfderiv I2 I2 zPos b v) = 0
      rw [h0, map_zero]
    replace hderiv := hderiv.trans hzero
    change (tangentSpaceCast I2 b (zPos.symm (zPos b))) ((mfderiv I2 I2 id b) v) = 0 at hderiv
    rw [mfderiv_id, ContinuousLinearMap.id_apply] at hderiv
    exact (tangentSpaceCast I2 b (zPos.symm (zPos b))).injective (by simpa using hderiv)
  have hβNeg_pos : ∀ b ∈ VNeg, ∀ v : TangentSpace I2 b, v ≠ 0 → 0 < βNeg b v v := by
    intro b hb v hv
    have hswap_b : DoubleE2.swap b ∈ VPos := by
      obtain ⟨a, ha, rfl⟩ := hb; rwa [DoubleE2.swap_involutive a]
    change 0 < inner ℝ (mfderiv I2 I2 zNegFun b v) (mfderiv I2 I2 zNegFun b v)
    refine real_inner_self_pos.mpr fun h0 ↦ hv ?_
    have hdz : mfderiv I2 I2 zPos (DoubleE2.swap b) (mfderiv I2 I2 DoubleE2.swap b v) = 0 := by
      have hc := mfderiv_comp b
        ((zPos.contMDiffOn_toFun.contMDiffAt (hVPos_open.mem_nhds hswap_b)).mdifferentiableAt (by simp))
        (DoubleE2.swap.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      have := congrArg (fun L ↦ L v) hc
      simpa [zNegFun, h0] using this.symm
    have hsv : mfderiv I2 I2 DoubleE2.swap b v = 0 := by
      by_contra hne
      have := hβPos_pos (DoubleE2.swap b) hswap_b _ hne
      change 0 < inner ℝ (mfderiv I2 I2 zPos _ _) (mfderiv I2 I2 zPos _ _) at this
      simp [hdz] at this
    have hc2 := mfderiv_comp b
      (DoubleE2.swap.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      (DoubleE2.swap.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    have heq : (DoubleE2.swap ∘ DoubleE2.swap : DoubleE2 C → DoubleE2 C) =ᶠ[𝓝 b] id :=
      Eventually.of_forall DoubleE2.swap_involutive
    have hderiv := congrArg (fun L ↦ L v) (heq.mfderiv_eq.symm.trans hc2)
    have hrhs : (mfderiv I2 I2 DoubleE2.swap (DoubleE2.swap b) ∘L mfderiv I2 I2 DoubleE2.swap b) v = 0 := by
      change mfderiv I2 I2 DoubleE2.swap (DoubleE2.swap b) (mfderiv I2 I2 DoubleE2.swap b v) = 0
      rw [hsv, map_zero]
    rw [hrhs] at hderiv
    change tangentSpaceCast I2 b (DoubleE2.swap (DoubleE2.swap b)) ((mfderiv I2 I2 id b) v) = 0 at hderiv
    rw [mfderiv_id, ContinuousLinearMap.id_apply] at hderiv
    exact (tangentSpaceCast I2 b (DoubleE2.swap (DoubleE2.swap b))).injective (by simpa using hderiv)
  let A : Bool → Set (DoubleE2 C) := fun i ↦ if i then ANeg else APos
  let U : Bool → Set (DoubleE2 C) := fun i ↦ if i then VNeg else VPos
  let β : Bool → (b : DoubleE2 C) → TangentSpace I2 b →L[ℝ] TangentSpace I2 b →L[ℝ] ℝ :=
    fun i ↦ if i then βNeg else βPos
  obtain ⟨g₁, hg₁⟩ := exists_contMDiffRiemannianMetric_inner_eq_of_locallyFinite
    (IB := I2) (n := (⊤ : ℕ∞)) (F := E2) (E := fun x : DoubleE2 C ↦ TangentSpace I2 x)
    (ι := Bool) (A := A) (U := U) (β := β)
    (fun i ↦ by cases i <;> simp [A, hAPos_closed, hANeg_closed])
    (locallyFinite_of_finite A)
    (fun i j hij ↦ by
      cases i <;> cases j
      · exact absurd rfl hij
      · exact hV_disj.mono inter_subset_left (image_mono inter_subset_left)
      · exact hV_disj.symm.mono (image_mono inter_subset_left) inter_subset_left
      · exact absurd rfl hij)
    (fun i ↦ by cases i <;> simp [U, hVPos_open, hVNeg_open])
    (fun i ↦ by
      cases i
      · exact inter_subset_left
      · exact image_mono inter_subset_left)
    (fun i ↦ by cases i; exact hβPos_sm; exact hβNeg_sm)
    (fun i b _ v w ↦ by
      cases i <;> simp only [β, Bool.false_eq_true, ↓reduceIte, βPos, βNeg,
        ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      · exact real_inner_comm _ _
      · exact real_inner_comm _ _)
    (fun i b hb v hv ↦ by
      cases i
      · exact hβPos_pos b hb v hv
      · exact hβNeg_pos b hb v hv)
  -- Average `g₁` with `swap^* g₁` to obtain a `swap`-invariant metric preserving flatness on `APos`.
  let g₁_pull : ContMDiffRiemannianMetric I2 ∞ E2 (fun x : DoubleE2 C ↦ TangentSpace I2 x) :=
    { inner := fun x ↦ (ContinuousLinearMap.precomp ℝ (mfderiv I2 I2 DoubleE2.swap x)).comp
        ((g₁.inner (DoubleE2.swap x)).comp (mfderiv I2 I2 DoubleE2.swap x))
      symm := fun x v w ↦ by
        simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply]
        exact g₁.symm _ _ _
      pos := fun x v hv ↦ by
        simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply]
        refine g₁.pos _ _ fun h0 ↦ hv ?_
        have hinv := (DoubleE2.swap.isInvertible_mfderiv (x := x) (by simp)).injective
        exact hinv (by simpa using h0)
      isVonNBounded := fun x ↦ by
        have hlinv := (DoubleE2.swap.isInvertible_mfderiv (x := x) (by simp))
        obtain ⟨L, hL⟩ := hlinv
        have hb := g₁.isVonNBounded (DoubleE2.swap x)
        have hpre : L.symm '' {u | g₁.inner (DoubleE2.swap x) u u < 1} =
            {v | g₁.inner (DoubleE2.swap x) (mfderiv I2 I2 DoubleE2.swap x v)
              (mfderiv I2 I2 DoubleE2.swap x v) < 1} := by
          ext v; constructor
          · rintro ⟨u, hu, rfl⟩; rw [← hL]; simpa using hu
          · intro hv; exact ⟨L v, by rw [← hL] at hv; exact hv, L.symm_apply_apply v⟩
        change Bornology.IsVonNBounded ℝ
          {v | g₁.inner (DoubleE2.swap x) (mfderiv I2 I2 DoubleE2.swap x v)
            (mfderiv I2 I2 DoubleE2.swap x v) < 1}
        rw [← hpre]
        exact hb.image L.symm.toContinuousLinearMap
      contMDiff := fun x ↦
        contMDiffAt_bilinearForm_pullback_local (g₁.contMDiff (DoubleE2.swap x))
          DoubleE2.swap.contMDiff.contMDiffAt }
  have hc_avg (x : DoubleE2 C) := convex_setOfPred_symm_pos_isVonNBounded
    (V := TangentSpace I2 x)
  have hm_avg (x : DoubleE2 C) := hc_avg x
    ⟨g₁.symm x, g₁.pos x, g₁.isVonNBounded x⟩
    ⟨g₁_pull.symm x, g₁_pull.pos x, g₁_pull.isVonNBounded x⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  let _ : ∀ x : DoubleE2 C, ContinuousAdd (TangentSpace I2 x →L[ℝ] ℝ) := fun _ ↦ inferInstance
  let g : ContMDiffRiemannianMetric I2 ∞ E2 (fun x : DoubleE2 C ↦ TangentSpace I2 x) :=
    { inner := fun x ↦ (1 / 2 : ℝ) • g₁.inner x + (1 / 2 : ℝ) • g₁_pull.inner x
      symm := fun x ↦ (hm_avg x).1
      pos := fun x ↦ (hm_avg x).2.1
      isVonNBounded := fun x ↦ (hm_avg x).2.2
      contMDiff := g₁.contMDiff.const_smul_section.add_section g₁_pull.contMDiff.const_smul_section }
  have hg_inner (x : DoubleE2 C) (v w : TangentSpace I2 x) :
      g.inner x v w = (1 / 2 : ℝ) * (g₁.inner x v w +
        g₁.inner (DoubleE2.swap x) (mfderiv I2 I2 DoubleE2.swap x v)
          (mfderiv I2 I2 DoubleE2.swap x w)) := by
    simp [g, g₁_pull, ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply]
    ring
  have hg_swap (x : DoubleE2 C) (v w : TangentSpace I2 x) :
      g.inner (DoubleE2.swap x) (mfderiv I2 I2 DoubleE2.swap x v)
        (mfderiv I2 I2 DoubleE2.swap x w) = g.inner x v w := by
    rw [hg_inner, hg_inner]
    have hcomp : ∀ u : TangentSpace I2 x,
        mfderiv I2 I2 DoubleE2.swap (DoubleE2.swap x) (mfderiv I2 I2 DoubleE2.swap x u) =
          tangentSpaceCast I2 x (DoubleE2.swap (DoubleE2.swap x)) u := by
      intro u
      have hc := mfderiv_comp x
        (DoubleE2.swap.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
        (DoubleE2.swap.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      have heq : (DoubleE2.swap ∘ DoubleE2.swap : DoubleE2 C → DoubleE2 C) =ᶠ[𝓝 x] id :=
        Eventually.of_forall DoubleE2.swap_involutive
      have hderiv := congrArg (fun L ↦ L u) (heq.mfderiv_eq.symm.trans hc)
      change tangentSpaceCast I2 x (DoubleE2.swap (DoubleE2.swap x)) ((mfderiv I2 I2 id x) u) =
        mfderiv I2 I2 DoubleE2.swap (DoubleE2.swap x) (mfderiv I2 I2 DoubleE2.swap x u) at hderiv
      rw [mfderiv_id, ContinuousLinearMap.id_apply] at hderiv
      exact hderiv.symm
    have hinner_eq :
        g₁.inner (DoubleE2.swap (DoubleE2.swap x))
          (mfderiv I2 I2 DoubleE2.swap (DoubleE2.swap x) (mfderiv I2 I2 DoubleE2.swap x v))
          (mfderiv I2 I2 DoubleE2.swap (DoubleE2.swap x) (mfderiv I2 I2 DoubleE2.swap x w)) =
        g₁.inner x v w := by
      rw [hcomp v, hcomp w]
      have hcast : ∀ (y : DoubleE2 C) (hy : x = y),
          g₁.inner y (tangentSpaceCast I2 x y v) (tangentSpaceCast I2 x y w) = g₁.inner x v w := by
        rintro _ rfl; rfl
      exact hcast _ (DoubleE2.swap_involutive x).symm
    rw [hinner_eq]
    ring
  have hg_flat (x : DoubleE2 C) (hx : x ∈ zPos.source) (hz : zPos x ∈ closedBall (0 : E2) 1)
      (v w : TangentSpace I2 x) :
      g.inner x v w = inner ℝ (mfderiv I2 I2 zPos x v) (mfderiv I2 I2 zPos x w) := by
    rw [hg_inner]
    have hxA : x ∈ APos := ⟨hx, hz⟩
    have hsxA : DoubleE2.swap x ∈ ANeg := ⟨x, hxA, rfl⟩
    have h1 : g₁.inner x v w = βPos x v w := by
      simpa [A, β] using congrArg (fun L ↦ L v w) (hg₁ false x hxA)
    have h2 : g₁.inner (DoubleE2.swap x) (mfderiv I2 I2 DoubleE2.swap x v)
        (mfderiv I2 I2 DoubleE2.swap x w) = βPos x v w := by
      have hb := congrArg (fun L ↦ L (mfderiv I2 I2 DoubleE2.swap x v)
          (mfderiv I2 I2 DoubleE2.swap x w)) (hg₁ true (DoubleE2.swap x) hsxA)
      simp only [β, ↓reduceIte] at hb
      rw [hb]
      have hcomp : ∀ u : TangentSpace I2 x,
          mfderiv I2 I2 zNegFun (DoubleE2.swap x) (mfderiv I2 I2 DoubleE2.swap x u) =
            mfderiv I2 I2 zPos x u := by
        intro u
        have hmem_ss : DoubleE2.swap (DoubleE2.swap x) ∈ VPos := by
          rw [DoubleE2.swap_involutive]; exact hx
        have h1' : ContMDiffAt I2 I2 ∞ zPos (DoubleE2.swap (DoubleE2.swap x)) :=
          zPos.contMDiffOn_toFun.contMDiffAt (hVPos_open.mem_nhds hmem_ss)
        have hc1 := mfderiv_comp (DoubleE2.swap x)
          (h1'.mdifferentiableAt (by simp))
          (DoubleE2.swap.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
        have hc2 := mfderiv_comp x
          (DoubleE2.swap.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
          (DoubleE2.swap.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
        have heq : (DoubleE2.swap ∘ DoubleE2.swap : DoubleE2 C → DoubleE2 C) =ᶠ[𝓝 x] id :=
          Eventually.of_forall DoubleE2.swap_involutive
        have hss : mfderiv I2 I2 DoubleE2.swap (DoubleE2.swap x)
            (mfderiv I2 I2 DoubleE2.swap x u) =
            tangentSpaceCast I2 x (DoubleE2.swap (DoubleE2.swap x)) u := by
          have hd := congrArg (fun L ↦ L u) (heq.mfderiv_eq.symm.trans hc2)
          change (tangentSpaceCast I2 x (DoubleE2.swap (DoubleE2.swap x))) ((mfderiv I2 I2 id x) u) =
            mfderiv I2 I2 DoubleE2.swap (DoubleE2.swap x) (mfderiv I2 I2 DoubleE2.swap x u) at hd
          rw [mfderiv_id, ContinuousLinearMap.id_apply] at hd
          exact hd.symm
        have hd1 := congrArg (fun L ↦ L (mfderiv I2 I2 DoubleE2.swap x u)) hc1
        change mfderiv I2 I2 zNegFun (DoubleE2.swap x) (mfderiv I2 I2 DoubleE2.swap x u) =
          mfderiv I2 I2 zPos (DoubleE2.swap (DoubleE2.swap x))
            (mfderiv I2 I2 DoubleE2.swap (DoubleE2.swap x) (mfderiv I2 I2 DoubleE2.swap x u)) at hd1
        rw [hd1, hss]
        have hcast : ∀ (y : DoubleE2 C) (hy : x = y),
            mfderiv I2 I2 zPos y (tangentSpaceCast I2 x y u) = mfderiv I2 I2 zPos x u := by
          rintro _ rfl; rfl
        exact hcast _ (DoubleE2.swap_involutive x).symm
      simp only [βPos, βNeg, ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
        hcomp v, hcomp w]
      exact innerSL_apply_apply ℝ _ _
    rw [h1, h2]
    change (1 / 2 : ℝ) * (inner ℝ (mfderiv I2 I2 zPos x v) (mfderiv I2 I2 zPos x w) +
      inner ℝ (mfderiv I2 I2 zPos x v) (mfderiv I2 I2 zPos x w)) =
      inner ℝ (mfderiv I2 I2 zPos x v) (mfderiv I2 I2 zPos x w)
    ring
  exact ⟨⟨xPos, xNeg, rfl, hxPos_not_col, ⟨x₀, hx₀_sig, rfl⟩, VPos, hVPos_open, hxPos_mem,
    hV_disj, zPos, rfl, hzPos_tgt, hzPos_center, g, hg_swap, hg_flat⟩⟩

end CollaredRegion

end SymmetricMetric

end LeanGeometry.Ilmanen1995
