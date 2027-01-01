module

public import LeanGeometry.Ilmanen1995.PolarLevelWinding
public import LeanGeometry.Ilmanen1995.RadialMaterialArea
import LeanGeometry.Ilmanen1995.SmallRadiusSliceWinding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The common winding and counted area of a material annulus

Ilmanen (1995), Lemma 12, pp. 26–27. The unsigned winding is independent
of scale. Integrating length on the whole range gives the quadratic
mass comparison, with coincident sheets counted separately.
-/

namespace LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas

open Filter Function Set Topology TopologicalSpace Metric MeasureTheory
open scoped ContDiff Manifold ENNReal

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "J" => Ioc (0 : ℝ) (2 * Real.pi)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (A : EmbeddedShrinkerChartAtlas E)
    {q : E} {R a b K : ℝ}

/-- Mass of the indicated material region, with multiplicities. -/
@[expose] public noncomputable def regionMass (U : Set A.manifold) : ℝ≥0∞ :=
  (μHE[2].withDensity (fun z ↦ (Nat.card ↥(U ∩ A.immersion ⁻¹' {z}) : ℝ≥0∞))) univ

private theorem regionMass_eq_integral {U : Opens A.manifold}
    (hfin : ∀ y, (A.immersion ⁻¹' {y}).Finite)
    {g : Plane → U} (hb : BijOn g (Ioo 0 R ×ˢ J) univ)
    (hG : ContDiffOn ℝ 1 (A.immersion ∘ Subtype.val ∘ g) (Ioo 0 R ×ˢ univ))
    (hi : ∀ p ∈ Ioo 0 R ×ˢ univ, Injective (fderiv ℝ (A.immersion ∘ Subtype.val ∘ g) p)) :
    A.regionMass U = ∫⁻ p in Ioo 0 R ×ˢ J,
      coareaAreaDensity (A.immersion ∘ Subtype.val ∘ g) (Ioo 0 R ×ˢ univ) p := by
  let F : U → E := A.immersion ∘ Subtype.val
  have hf (z) : (F ⁻¹' {z}).Finite :=
    show ((Subtype.val : U → A.manifold) ⁻¹' (A.immersion ⁻¹' {z})).Finite from
      (hfin z).preimage Subtype.val_injective.injOn
  have he (z) : Nat.card ↥((U : Set A.manifold) ∩ A.immersion ⁻¹' {z}) =
      Nat.card ↥(F ⁻¹' {z}) := by
    have h : BijOn (Subtype.val : U → A.manifold) (F ⁻¹' {z})
        ((U : Set A.manifold) ∩ A.immersion ⁻¹' {z}) :=
      ⟨fun x hx ↦ ⟨x.2,hx⟩, Subtype.val_injective.injOn,
        fun x hx ↦ ⟨⟨x,hx.1⟩,hx.2,rfl⟩⟩
    exact (Nat.card_congr (h.equiv _)).symm
  unfold regionMass
  simp_rw [he]
  exact counted_hausdorff_area_eq_gram_integral (isOpen_Ioo.prod isOpen_univ)
    (measurableSet_Ioo.prod measurableSet_Ioc) (fun _ hp ↦ ⟨hp.1,trivial⟩) hb hf hG hi

/-- The same positive integer works at every radius on the connected
annulus, and gives the area with quadratic error in tilt and height.
There is no global injectivity assumption on the ambient immersion. -/
public theorem exists_annular_index_and_mass (U : Opens A.manifold)
    (hconn : IsConnected (U : Set A.manifold))
    (hr : ∀ x : U, ‖A.immersion x - q‖ ∈ Ioo 0 R)
    (hc : ∀ c d : ℝ, 0 < c → d < R → IsCompact {x : U | ‖A.immersion x - q‖ ∈ Icc c d})
    (hfin : ∀ y, (A.immersion ⁻¹' {y}).Finite)
    (ha : a^2 ≤ 1/2) (hδ : 2 * ((a+b)^2 + b^2) ≤ 1/2)
    (hgap : 2 * (2 * ((a+b)^2 + b^2)) * K < Real.pi)
    (hw : ∀ s ∈ Ioo 0 R, A.HasBoundedTraversalWindings q s K a b U) :
    let δ := 2 * ((a+b)^2 + b^2)
    ∃ κ : ℕ, 0 < κ ∧ (κ : ℝ) * Real.pi ≤ K ∧
      A.regionMass U ≠ ⊤ ∧
      |(A.regionMass U).toReal - κ * Real.pi * R^2| ≤
        2 * (δ + a^2) * (κ * Real.pi * R^2) ∧
      ∀ s ∈ Ioo 0 R, ∃ (γ : ℝ → A.manifold) (P : Submodule ℝ E)
        (e : P ≃ₗᵢ[ℝ] ℂ) (k : ℤ), k.natAbs = κ ∧
        HasSliceWinding A.immersion (U ∩ A.immersion ⁻¹' sphere q s) q
          (sliceProjection e) s (2 * Real.pi) δ γ k := by
  intro δ
  obtain ⟨x,hx⟩ := hconn.nonempty
  have hR : 0 < R := (hr ⟨x,hx⟩).1.trans (hr ⟨x,hx⟩).2
  have hn (y : U) : A.annularNormalHeight q y ≤ a * ‖A.immersion y - q‖ :=
    (hw _ (hr y)).1 y y.2 rfl
  have hn' (y : U) : A.annularNormalHeight q y < ‖A.immersion y - q‖ :=
    (hn y).trans_lt (mul_lt_of_lt_one_left (hr y).1 (by nlinarith only [ha, sq_nonneg (a-1)]))
  obtain ⟨g,hg,hi,hlev,hper,hbij⟩ := A.exists_polar_coordinates U hconn hr hc hn'
  let G : Plane → E := A.immersion ∘ Subtype.val ∘ g
  let Γ (s t : ℝ) := (g (s,t) : A.manifold)
  have hG : ContDiffOn ℝ 1 G (Ioo 0 R ×ˢ univ) :=
    (contMDiffOn_iff_contDiffOn.mp (A.contMDiff_immersion.comp_contMDiffOn hg)).of_le (by simp)
  have ht (p) (hp : p ∈ Ioo 0 R ×ˢ (univ : Set ℝ)) :=
    A.polar_tangent (hg.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)) (hi p hp)
  have hi' (p) (hp : p ∈ Ioo 0 R ×ˢ (univ : Set ℝ)) : Injective (fderiv ℝ G p) := (ht p hp).1
  have hnG (p) (hp : p ∈ Ioo 0 R ×ˢ (univ : Set ℝ)) :
      ‖(fderiv ℝ G p).rangeᗮ.starProjection (G p - q)‖ ≤ a * p.1 := by
    unfold G
    rw [congrArg (fun P : Submodule ℝ E ↦ P.starProjection) (ht p hp).2, ← hlev p hp]
    exact hn (g p)
  have hm := radial_band_mass_bounds hG Real.two_pi_pos (by linarith only [ha] : a^2 ≤ 1)
    hi' hlev hnG
  dsimp only at hm
  rw [← A.regionMass_eq_integral hfin hbij hG hi'] at hm
  have htrav (s) (hs : s ∈ Ioo 0 R) :=
    A.winding_of_polar_coordinates hg hi hlev hper hbij hs (hw s hs)
  have hδ' : δ ∈ Icc 0 (1/2) := ⟨by unfold δ; positivity, hδ⟩
  obtain ⟨κ,hκ,hall⟩ := exists_common_slice_winding (Γ := Γ) (F := A.immersion)
    (V := fun s ↦ U ∩ A.immersion ⁻¹' sphere q s) (q := q) (T := 2 * Real.pi)
    isPreconnected_Ioo (Set.nonempty_Ioo.mpr hR) (fun _ hs ↦ hs.1) hδ' hgap
    (continuous_angular_speed hG) (fun s hs ↦ (htrav s hs).1) (by
      intro s hs
      obtain ⟨P,e,k,_,hk⟩ := (htrav s hs).2
      exact ⟨P,e,k,hk⟩)
  have hδ₁ : δ ∈ Icc 0 1 := ⟨hδ'.1,hδ'.2.trans (by norm_num)⟩
  have hl := radial_length_lintegral_bounds (κ := κ)
    (L := fun s ↦ ∫ t in (0:ℝ)..(2*Real.pi), ‖deriv (A.immersion ∘ Γ s) t‖) hR hδ₁ (by
      intro s hs
      obtain ⟨P,e,k,rfl,hk⟩ := (hall s hs).1
      exact hk.length)
  obtain ⟨hf,herr⟩ := radial_mass_error_of_bounds ha hδ₁
    (by positivity : 0 ≤ (κ : ℝ) * Real.pi * R^2) hm hl
  refine ⟨κ,hκ,?_,hf,herr,?_⟩
  · obtain ⟨s,hs⟩ := Set.nonempty_Ioo.mpr hR
    obtain ⟨P,e,k,hk',hk⟩ := (hall s hs).1
    rw [← hk']
    exact hk.natAbs_mul_pi_le hs.1 hδ (htrav s hs).1
  · intro s hs
    exact ⟨Γ s, (hall s hs).1⟩

end LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas
