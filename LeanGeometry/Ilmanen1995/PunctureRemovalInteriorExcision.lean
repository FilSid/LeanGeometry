module

public import LeanGeometry.Ilmanen1995.PunctureRemovalSubsurfaceHomology
import all LeanGeometry.Ilmanen1995.PunctureRemovalSubsurfacePush
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.MayerVietoris
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Puncture
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditional interior disk excision & puncture-removal genus bound
(Ilmanen 1995, Theorem 1, Step 4 — final closure)

Proves `exists_subsurface_excising_interior_point` by excising a small coordinate disk inside an
interior chart of `S` itself, computing `χ(S¹) = 0` directly from `TauCeti`'s universe-polymorphic
sphere CW type, and applying `materialTwiceCappedGenus_punctureFilling_le_of_interior_step`. -/

namespace LeanGeometry.Ilmanen1995

open AlgebraicTopology CategoryTheory Filter Metric Module Set Topology TauCeti
open scoped ContDiff InnerProductSpace Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

/-! ## Section 1: Sphere homology, annulus retraction, and Mayer–Vietoris excision -/

private abbrev E2u.{v} := EuclideanSpace ℝ (ULift.{v} (Fin 2))

private theorem finrank_e2u.{v} : Module.finrank ℝ E2u.{v} = 2 := by
  simp [E2u]

private noncomputable def e2IsoE2u.{v} : E2 ≃ₗᵢ[ℝ] E2u.{v} where
  toFun x := WithLp.toLp 2 (fun i : ULift.{v} (Fin 2) ↦ x i.down)
  invFun y := WithLp.toLp 2 (fun i : Fin 2 ↦ y ⟨i⟩)
  left_inv _ := by ext i; rfl
  right_inv _ := by ext ⟨i⟩; rfl
  map_add' _ _ := by ext ⟨i⟩; rfl
  map_smul' _ _ := by ext ⟨i⟩; rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1

private theorem eulerChar_sphere_e2u.{v} :
    TauCeti.eulerChar ↥(sphere (0 : E2u.{v}) 1) = 0 := by
  rw [TauCeti.eulerChar_sphere_eq_one_sub, finrank_e2u]
  norm_num

private noncomputable def annulusToSphere.{v} (c : E2) {r : ℝ} (hr : 0 < r) :
    C(↥(ball c (2 * r) \ closedBall c (r / 2)), ↥(sphere (0 : E2u.{v}) 1)) :=
  ⟨fun x ↦
    let y : E2u.{v} := e2IsoE2u.{v} (x.val - c)
    ⟨‖y‖⁻¹ • y, by
      have hpos : r / 2 < ‖x.val - c‖ := by
        simpa [mem_closedBall, dist_eq_norm, not_le] using x.2.2
      have hny : 0 < ‖y‖ := by
        have : ‖y‖ = ‖x.val - c‖ := e2IsoE2u.{v}.norm_map _
        linarith
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hny), inv_mul_cancel₀ hny.ne']⟩,
  by
    have hcont : Continuous (fun x : ↥(ball c (2 * r) \ closedBall c (r / 2)) ↦
        e2IsoE2u.{v} (x.val - c)) :=
      e2IsoE2u.{v}.continuous.comp (continuous_subtype_val.sub continuous_const)
    have hinv : Continuous (fun x : ↥(ball c (2 * r) \ closedBall c (r / 2)) ↦
        ‖e2IsoE2u.{v} (x.val - c)‖⁻¹) :=
      (continuous_norm.comp hcont).inv₀ fun x ↦ by
        have hpos : r / 2 < ‖x.val - c‖ := by
          simpa [mem_closedBall, dist_eq_norm, not_le] using x.2.2
        have hne : ‖e2IsoE2u.{v} (x.val - c)‖ = ‖x.val - c‖ := e2IsoE2u.{v}.norm_map _
        exact ne_of_gt (show 0 < ‖e2IsoE2u.{v} (x.val - c)‖ by rw [hne]; linarith)
    exact (hinv.smul hcont).subtype_mk _⟩

private noncomputable def annulusHomotopyEquivSphere.{v} (c : E2) {r : ℝ} (hr : 0 < r) :
    ContinuousMap.HomotopyEquiv
      ↥(ball c (2 * r) \ closedBall c (r / 2))
      ↥(sphere (0 : E2u.{v}) 1) where
  toFun := annulusToSphere.{v} c hr
  invFun :=
    let invMap : ↥(sphere (0 : E2u.{v}) 1) → ↥(ball c (2 * r) \ closedBall c (r / 2)) :=
      fun y ↦ ⟨c + r • e2IsoE2u.{v}.symm y.val, by
        have hy : ‖e2IsoE2u.{v}.symm y.val‖ = 1 := by
          rw [e2IsoE2u.{v}.symm.norm_map]
          exact mem_sphere_zero_iff_norm.mp y.2
        refine ⟨?_, ?_⟩
        · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hy, mul_one,
            Real.norm_eq_abs, abs_of_pos hr]; linarith
        · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hy, mul_one,
            Real.norm_eq_abs, abs_of_pos hr]; linarith⟩
    have hcont : Continuous (fun y : ↥(sphere (0 : E2u.{v}) 1) ↦ (invMap y).val) :=
      (continuous_const (y := c)).add
        ((continuous_const (y := r)).smul
          (e2IsoE2u.{v}.symm.continuous.comp continuous_subtype_val))
    ⟨invMap, hcont.subtype_mk (fun y ↦ (invMap y).2)⟩
  left_inv :=
    Nonempty.intro (α := ContinuousMap.Homotopy _ _) {
      toFun := fun p ↦
        let t : ℝ := (p.1 : ℝ)
        let v : E2 := p.2.val - c
        let s : ℝ := (1 - t) * r + t * ‖v‖
        ⟨c + (s / ‖v‖) • v, by
          have hv_gt : r / 2 < ‖v‖ := by
            simpa [v, mem_closedBall, dist_eq_norm, not_le] using p.2.2.2
          have hv_lt : ‖v‖ < 2 * r := by
            simpa [v, mem_ball, dist_eq_norm] using p.2.2.1
          have ht0 : 0 ≤ t := p.1.2.1
          have ht1 : t ≤ 1 := p.1.2.2
          have hs_gt : r / 2 < s := by nlinarith
          have hs_lt : s < 2 * r := by nlinarith
          have hnv : ‖(s / ‖v‖) • v‖ = s := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) (by linarith)),
              div_mul_cancel₀ _ (by linarith)]
          refine ⟨?_, ?_⟩
          · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hnv]; exact hs_lt
          · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hnv]; exact not_le.mpr hs_gt⟩
      continuous_toFun := by
        have ht : Continuous (fun p : unitInterval × ↥(ball c (2 * r) \ closedBall c (r / 2)) ↦
            (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
        have hv : Continuous (fun p : unitInterval × ↥(ball c (2 * r) \ closedBall c (r / 2)) ↦
            p.2.val - c) := (continuous_subtype_val.comp continuous_snd).sub continuous_const
        have hnv : Continuous (fun p : unitInterval × ↥(ball c (2 * r) \ closedBall c (r / 2)) ↦
            ‖p.2.val - c‖) := continuous_norm.comp hv
        have hne : ∀ p : unitInterval × ↥(ball c (2 * r) \ closedBall c (r / 2)),
            ‖p.2.val - c‖ ≠ 0 := fun p ↦ by
          have hv_gt : r / 2 < ‖p.2.val - c‖ := by
            simpa [mem_closedBall, dist_eq_norm, not_le] using p.2.2.2
          linarith
        exact Continuous.subtype_mk
          (continuous_const.add
            (((((continuous_const.sub ht).mul continuous_const).add (ht.mul hnv)).div hnv hne).smul hv)) _
      map_zero_left := fun x ↦ by
        apply Subtype.ext
        change c + (((1 - (0 : ℝ)) * r + (0 : ℝ) * ‖x.val - c‖) / ‖x.val - c‖) • (x.val - c) =
          c + r • e2IsoE2u.{v}.symm (‖e2IsoE2u.{v} (x.val - c)‖⁻¹ • e2IsoE2u.{v} (x.val - c))
        rw [e2IsoE2u.{v}.norm_map, map_smul, e2IsoE2u.{v}.symm_apply_apply, smul_smul]
        simp [div_eq_mul_inv]
      map_one_left := fun x ↦ by
        have hv_gt : r / 2 < ‖x.val - c‖ := by
          simpa [mem_closedBall, dist_eq_norm, not_le] using x.2.2
        apply Subtype.ext
        change c + (((1 - (1 : ℝ)) * r + (1 : ℝ) * ‖x.val - c‖) / ‖x.val - c‖) • (x.val - c) = x.val
        simp [div_self (by linarith : ‖x.val - c‖ ≠ 0)] }
  right_inv :=
    Nonempty.intro (α := ContinuousMap.Homotopy _ _) {
      toFun := fun p ↦ p.2
      continuous_toFun := continuous_snd
      map_zero_left := fun y ↦ by
        apply Subtype.ext
        have hy : ‖y.val‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
        have hcalc : ‖e2IsoE2u.{v} ((c + r • e2IsoE2u.{v}.symm y.val) - c)‖⁻¹ •
            e2IsoE2u.{v} ((c + r • e2IsoE2u.{v}.symm y.val) - c) = y.val := by
          rw [add_sub_cancel_left, map_smul, e2IsoE2u.{v}.apply_symm_apply, norm_smul, hy, mul_one,
            Real.norm_eq_abs, abs_of_pos hr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
        exact hcalc.symm
      map_one_left := fun _ ↦ rfl }

private noncomputable def isoToLinearEquiv.{v} {R : Type v} [Ring R] {M N : ModuleCat.{v} R}
    (iso : M ≅ N) : M ≃ₗ[R] N :=
  LinearEquiv.ofLinearMap iso.hom.hom iso.inv.hom
    (by ext x; have := congrArg (fun f : N ⟶ N ↦ f.hom x) iso.inv_hom_id; exact this)
    (by ext x; have := congrArg (fun f : M ⟶ M ↦ f.hom x) iso.hom_inv_id; exact this)

private theorem singularHomology_homotopyEquiv_iso.{v} {X Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    Nonempty (
      ((singularHomologyFunctor (ModuleCat.{v} (ULift.{v} (ZMod 2))) n).obj
        (ModuleCat.of (ULift.{v} (ZMod 2)) (ULift.{v} (ZMod 2)))).obj (TopCat.of X) ≅
      ((singularHomologyFunctor (ModuleCat.{v} (ULift.{v} (ZMod 2))) n).obj
        (ModuleCat.of (ULift.{v} (ZMod 2)) (ULift.{v} (ZMod 2)))).obj (TopCat.of Y)) := by
  let G := (singularHomologyFunctor (ModuleCat.{v} (ULift.{v} (ZMod 2))) n).obj
    (ModuleCat.of (ULift.{v} (ZMod 2)) (ULift.{v} (ZMod 2)))
  let f : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom e.toFun
  let g : TopCat.of Y ⟶ TopCat.of X := TopCat.ofHom e.invFun
  have hfg : TopCat.Homotopy (f ≫ g) (𝟙 _) := e.left_inv.some
  have hgf : TopCat.Homotopy (g ≫ f) (𝟙 _) := e.right_inv.some
  exact ⟨{
    hom := G.map f
    inv := G.map g
    hom_inv_id := by
      rw [← G.map_comp]
      exact (hfg.congr_homologyMap_singularChainComplexFunctor _ n).trans (G.map_id _)
    inv_hom_id := by
      rw [← G.map_comp]
      exact (hgf.congr_homologyMap_singularChainComplexFunctor _ n).trans (G.map_id _) }⟩

private theorem singularHomology_homotopyEquiv_finrank_eq.{v} {X Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    Module.finrank (ULift.{v} (ZMod 2))
      (((singularHomologyFunctor (ModuleCat.{v} (ULift.{v} (ZMod 2))) n).obj
        (ModuleCat.of (ULift.{v} (ZMod 2)) (ULift.{v} (ZMod 2)))).obj (TopCat.of X)) =
    Module.finrank (ULift.{v} (ZMod 2))
      (((singularHomologyFunctor (ModuleCat.{v} (ULift.{v} (ZMod 2))) n).obj
        (ModuleCat.of (ULift.{v} (ZMod 2)) (ULift.{v} (ZMod 2)))).obj (TopCat.of Y)) := by
  obtain ⟨iso⟩ := singularHomology_homotopyEquiv_iso e n
  exact (isoToLinearEquiv iso).finrank_eq

private theorem singularHomology_homotopyEquiv_finite.{v} {X Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ)
    [Module.Finite (ULift.{v} (ZMod 2))
      (((singularHomologyFunctor (ModuleCat.{v} (ULift.{v} (ZMod 2))) n).obj
        (ModuleCat.of (ULift.{v} (ZMod 2)) (ULift.{v} (ZMod 2)))).obj (TopCat.of Y))] :
    Module.Finite (ULift.{v} (ZMod 2))
      (((singularHomologyFunctor (ModuleCat.{v} (ULift.{v} (ZMod 2))) n).obj
        (ModuleCat.of (ULift.{v} (ZMod 2)) (ULift.{v} (ZMod 2)))).obj (TopCat.of X)) := by
  obtain ⟨iso⟩ := singularHomology_homotopyEquiv_iso e n
  exact Module.Finite.equiv (isoToLinearEquiv iso).symm

private theorem eulerChar_eq_sub_one_of_annulus_cover.{v} {T T₁ : Type v}
    [TopologicalSpace T] [TopologicalSpace T₁] {U V : Set T}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (eU : ContinuousMap.HomotopyEquiv U T₁)
    (eV : ContinuousMap.HomotopyEquiv V (PUnit.{v + 1}))
    (eI : ContinuousMap.HomotopyEquiv ↥(U ∩ V) ↥(sphere (0 : E2u.{v}) 1))
    (hT_fin : ∀ n, Module.Finite (ULift.{v} (ZMod 2))
      (((singularHomologyFunctor (ModuleCat.{v} (ULift.{v} (ZMod 2))) n).obj
        (ModuleCat.of (ULift.{v} (ZMod 2)) (ULift.{v} (ZMod 2)))).obj (TopCat.of T)))
    (hT₁_fin : ∀ n, Module.Finite (ULift.{v} (ZMod 2))
      (((singularHomologyFunctor (ModuleCat.{v} (ULift.{v} (ZMod 2))) n).obj
        (ModuleCat.of (ULift.{v} (ZMod 2)) (ULift.{v} (ZMod 2)))).obj (TopCat.of T₁)))
    (hT_van : ∀ n, 2 < n → Subsingleton
      (((singularHomologyFunctor (ModuleCat.{v} (ULift.{v} (ZMod 2))) n).obj
        (ModuleCat.of (ULift.{v} (ZMod 2)) (ULift.{v} (ZMod 2)))).obj (TopCat.of T)))
    (hT₁_van : ∀ n, 2 < n → Subsingleton
      (((singularHomologyFunctor (ModuleCat.{v} (ULift.{v} (ZMod 2))) n).obj
        (ModuleCat.of (ULift.{v} (ZMod 2)) (ULift.{v} (ZMod 2)))).obj (TopCat.of T₁))) :
    materialEulerCharacteristic T₁ = materialEulerCharacteristic T - 1 := by
  let k := ULift.{v} (ZMod 2)
  let _ : ∀ n, Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{v} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of ↥(sphere (0 : E2u.{v}) 1))) := fun n ↦
    TauCeti.finite_singularHomology_of_finiteCWType ↥(sphere (0 : E2u.{v}) 1) (ModuleCat.of k k) n
  let _ : ∀ n, Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{v} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of PUnit.{v + 1})) := fun n ↦
    TauCeti.finite_singularHomology_of_finiteCWType PUnit.{v + 1} (ModuleCat.of k k) n
  let _ : ∀ n, Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{v} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of ↥(U ∩ V))) := fun n ↦ singularHomology_homotopyEquiv_finite eI n
  let _ : ∀ n, Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{v} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of U)) := fun n ↦ by
    let _ := hT₁_fin n
    exact singularHomology_homotopyEquiv_finite eU n
  let _ : ∀ n, Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{v} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of V)) := fun n ↦ singularHomology_homotopyEquiv_finite eV n
  let _ : ∀ n, Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{v} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of T)) := hT_fin
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1
    (TauCeti.eventually_isZero_singularHomology_of_finiteCWType
      ↥(sphere (0 : E2u.{v}) 1) (ModuleCat.of k k))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1
    (TauCeti.eventually_isZero_singularHomology_of_finiteCWType
      PUnit.{v + 1} (ModuleCat.of k k))
  let N := max 3 (max N₁ N₂)
  have hI_zero : ∀ n, N ≤ n → Module.finrank k
      (((singularHomologyFunctor (ModuleCat.{v} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of ↥(U ∩ V))) = 0 := fun n hn ↦ by
    rw [singularHomology_homotopyEquiv_finrank_eq eI n]
    exact ModuleCat.finrank_eq_zero_of_isZero
      (hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn))
  have hV_zero : ∀ n, N ≤ n → Module.finrank k
      (((singularHomologyFunctor (ModuleCat.{v} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of V)) = 0 := fun n hn ↦ by
    rw [singularHomology_homotopyEquiv_finrank_eq eV n]
    exact ModuleCat.finrank_eq_zero_of_isZero
      (hN₂ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn))
  have hT_zero : ∀ n, N ≤ n → Module.finrank k
      (((singularHomologyFunctor (ModuleCat.{v} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of T)) = 0 := fun n hn ↦ by
    let _ := hT_van n (by omega)
    exact Module.finrank_zero_of_subsingleton
  have hU_zero : ∀ n, N ≤ n → Module.finrank k
      (((singularHomologyFunctor (ModuleCat.{v} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of U)) = 0 := fun n hn ↦ by
    rw [singularHomology_homotopyEquiv_finrank_eq eU n]
    let _ := hT₁_van n (by omega)
    exact Module.finrank_zero_of_subsingleton
  have hI_supp : (Function.support fun n ↦ Module.finrank k
      (((singularHomologyFunctor (ModuleCat.{v} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of ↥(U ∩ V)))).Finite :=
    (finite_Iio N).subset fun n hn ↦ not_le.1 fun h ↦ hn (hI_zero n h)
  have key := TauCeti.finsum_finrank_singularHomology_mayerVietoris (X := TopCat.of T) hU hV hUV k hI_supp
  rw [finsum_eq_sum_of_support_subset (s := Finset.range N) _ fun n hn ↦ by
    rw [Finset.coe_range, mem_Iio]; by_contra h
    have hle := not_lt.1 h
    exact hn (by simp [hI_zero n hle, hU_zero n hle, hV_zero n hle, hT_zero n hle])] at key
  have hχI : ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * (Module.finrank k
      (((singularHomologyFunctor (ModuleCat.{v} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of ↥(U ∩ V))) : ℤ) = 0 := by
    trans (∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * (Module.finrank k
      (((singularHomologyFunctor (ModuleCat.{v} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of ↥(sphere (0 : E2u.{v}) 1))) : ℤ))
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [singularHomology_homotopyEquiv_finrank_eq eI n]
    · rw [← finsum_eq_sum_of_support_subset (s := Finset.range N) _ fun n hn ↦ by
        rw [Finset.coe_range, mem_Iio]; by_contra h
        have hz := ModuleCat.finrank_eq_zero_of_isZero
          (hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (not_lt.1 h)))
        exact hn (by dsimp only; rw [hz]; simp)]
      rw [← TauCeti.eulerChar_eq_finsum_finrank_singularHomology ↥(sphere (0 : E2u.{v}) 1) k]
      exact eulerChar_sphere_e2u
  have hχV : ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * (Module.finrank k
      (((singularHomologyFunctor (ModuleCat.{v} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of V)) : ℤ) = 1 := by
    trans (∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * (Module.finrank k
      (((singularHomologyFunctor (ModuleCat.{v} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of PUnit.{v + 1})) : ℤ))
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [singularHomology_homotopyEquiv_finrank_eq eV n]
    · rw [← finsum_eq_sum_of_support_subset (s := Finset.range N) _ fun n hn ↦ by
        rw [Finset.coe_range, mem_Iio]; by_contra h
        have hz := ModuleCat.finrank_eq_zero_of_isZero
          (hN₂ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (not_lt.1 h)))
        exact hn (by dsimp only; rw [hz]; simp)]
      rw [← TauCeti.eulerChar_eq_finsum_finrank_singularHomology PUnit.{v + 1} k,
        TauCeti.eulerChar_of_contractibleSpace]
  have h3N : 3 ≤ N := le_max_left 3 (max N₁ N₂)
  have hχU : ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * (Module.finrank k
      (((singularHomologyFunctor (ModuleCat.{v} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of U)) : ℤ) = materialEulerCharacteristic T₁ := by
    unfold materialEulerCharacteristic GradedObject.eulerChar
    rw [finsum_eq_sum_of_support_subset (s := Finset.range N) _ fun n hn ↦ by
      rw [Finset.coe_range, mem_Iio]; by_contra h
      have hgt : 2 < n := by have hle : N ≤ n := not_lt.1 h; omega
      let _ := hT₁_van n hgt
      exact hn (by dsimp only; rw [Module.finrank_zero_of_subsingleton]; simp)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [singularHomology_homotopyEquiv_finrank_eq eU n]
    simp [ComplexShape.χ]
  have hχT : ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * (Module.finrank k
      (((singularHomologyFunctor (ModuleCat.{v} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of T)) : ℤ) = materialEulerCharacteristic T := by
    unfold materialEulerCharacteristic GradedObject.eulerChar
    rw [finsum_eq_sum_of_support_subset (s := Finset.range N) _ fun n hn ↦ by
      rw [Finset.coe_range, mem_Iio]; by_contra h
      have hgt : 2 < n := by have hle : N ≤ n := not_lt.1 h; omega
      let _ := hT_van n hgt
      exact hn (by dsimp only; rw [Module.finrank_zero_of_subsingleton]; simp)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [k]
    simp [ComplexShape.χ]
  simp only [Nat.cast_add, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at key
  linarith

/-! ## Section 2: Small topological & boundary helpers -/

private theorem range_half2 :
    range (𝓡∂ 2 : EuclideanHalfSpace 2 → E2) = {v : E2 | 0 ≤ v 0} := by
  ext v; simp only [mem_range, mem_ofPred_eq]
  exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.2, fun hv ↦ ⟨⟨v, hv⟩, rfl⟩⟩

private theorem isOpen_posHalf : IsOpen {v : E2 | 0 < v 0} :=
  isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous

private theorem mem_interior_half2 (v : E2) :
    v ∈ interior {z : E2 | 0 ≤ z 0} ↔ 0 < v 0 := by
  constructor
  · intro hv
    refine lt_of_le_of_ne (interior_subset hv) fun h0 ↦ ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior v hv
    let e0 : E2 := WithLp.toLp 2 ![1, 0]
    have he0 : ‖e0‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e0]
    let w : E2 := v - (ε / 2) • e0
    have hw : w ∈ ball v ε := by
      rw [mem_ball, dist_eq_norm, show w - v = -(ε / 2) • e0 by simp [w],
        norm_smul, he0, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε)]
      linarith
    have hw0 : 0 ≤ w 0 := interior_subset (hball hw)
    have hval : w 0 = -ε / 2 := by
      change v 0 - (ε / 2) * (1 : ℝ) = -ε / 2; rw [← h0]; ring
    linarith
  · intro hv
    exact mem_interior.mpr ⟨{z : E2 | 0 < z 0}, fun z hz ↦ show 0 ≤ z 0 from le_of_lt (show 0 < z 0 from hz), isOpen_posHalf, hv⟩

private theorem mem_boundary_half2_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] (x : M) :
    x ∈ (𝓡∂ 2).boundary M ↔ ((chartAt (EuclideanHalfSpace 2) x x).1 : E2) 0 = 0 := by
  have hx : x ∈ (chartAt (EuclideanHalfSpace 2) x).source := mem_chart_source _ x
  change (𝓡∂ 2).IsBoundaryPoint x ↔ _
  rw [(chartAt (EuclideanHalfSpace 2) x).isBoundaryPoint_iff_mem_frontier_range (I := 𝓡∂ 2) hx]
  have hclosed : IsClosed {v : E2 | 0 ≤ v 0} :=
    isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  rw [range_half2, hclosed.frontier_eq, Set.mem_sdiff, mem_interior_half2]
  constructor
  · rintro ⟨hge, hnot⟩
    exact le_antisymm (le_of_not_gt hnot) (show 0 ≤ ((chartAt (EuclideanHalfSpace 2) x x).1 : E2) 0 from hge)
  · intro heq
    refine ⟨show 0 ≤ ((chartAt (EuclideanHalfSpace 2) x x).1 : E2) 0 by linarith,
      fun h ↦ by change 0 < ((chartAt (EuclideanHalfSpace 2) x x).1 : E2) 0 at h; linarith⟩

private theorem isPreconnected_preimage_inl {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {a : A} : IsPreconnected (Sum.inl ⁻¹' connectedComponent (Sum.inl a : A ⊕ B) : Set A) := by
  intro U₁ U₂ hU₁ hU₂ hcov h₁ h₂
  have hsub : connectedComponent (Sum.inl a : A ⊕ B) ⊆ range Sum.inl := by
    intro z hz
    by_contra hnot
    have hmem : z ∈ range Sum.inr := by
      cases z with | inl _ => exact absurd ⟨_, rfl⟩ hnot | inr b => exact ⟨b, rfl⟩
    obtain ⟨w, _, hw1, hw2⟩ := isPreconnected_connectedComponent (range Sum.inl) (range Sum.inr)
      isOpen_range_inl isOpen_range_inr
      (fun y _ ↦ by cases y with | inl x => exact Or.inl ⟨x, rfl⟩ | inr x => exact Or.inr ⟨x, rfl⟩)
      ⟨Sum.inl a, mem_connectedComponent, a, rfl⟩ ⟨z, hz, hmem⟩
    obtain ⟨_, rfl⟩ := hw1; obtain ⟨_, h⟩ := hw2; cases h
  obtain ⟨z, hzC, ⟨x₁, hx₁U, hz1⟩, ⟨x₂, hx₂U, hz2⟩⟩ :=
    isPreconnected_connectedComponent (Sum.inl '' U₁) (Sum.inl '' U₂)
      (isOpen_sum_iff.mpr ⟨by rw [Set.preimage_image_eq _ Sum.inl_injective]; exact hU₁, by simp⟩) (isOpen_sum_iff.mpr ⟨by rw [Set.preimage_image_eq _ Sum.inl_injective]; exact hU₂, by simp⟩)
      (fun y hy ↦ by
        obtain ⟨x, rfl⟩ := hsub hy
        rcases hcov hy with h | h
        · exact Or.inl ⟨x, h, rfl⟩
        · exact Or.inr ⟨x, h, rfl⟩)
      (let ⟨x, hxC, hxU⟩ := h₁; ⟨Sum.inl x, hxC, x, hxU, rfl⟩)
      (let ⟨x, hxC, hxU⟩ := h₂; ⟨Sum.inl x, hxC, x, hxU, rfl⟩)
  have hx12 : x₁ = x₂ := Sum.inl.inj (hz1.trans hz2.symm)
  exact ⟨x₁, by rwa [← hz1] at hzC, hx₁U, hx12 ▸ hx₂U⟩

private theorem isPreconnected_preimage_inr {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {b : B} : IsPreconnected (Sum.inr ⁻¹' connectedComponent (Sum.inr b : A ⊕ B) : Set B) := by
  intro U₁ U₂ hU₁ hU₂ hcov h₁ h₂
  have hsub : connectedComponent (Sum.inr b : A ⊕ B) ⊆ range Sum.inr := by
    intro z hz
    by_contra hnot
    have hmem : z ∈ range Sum.inl := by
      cases z with | inl a => exact ⟨a, rfl⟩ | inr _ => exact absurd ⟨_, rfl⟩ hnot
    obtain ⟨w, _, hw1, hw2⟩ := isPreconnected_connectedComponent (range Sum.inl) (range Sum.inr)
      isOpen_range_inl isOpen_range_inr
      (fun y _ ↦ by cases y with | inl x => exact Or.inl ⟨x, rfl⟩ | inr x => exact Or.inr ⟨x, rfl⟩)
      ⟨z, hz, hmem⟩ ⟨Sum.inr b, mem_connectedComponent, b, rfl⟩
    obtain ⟨_, rfl⟩ := hw1; obtain ⟨_, h⟩ := hw2; cases h
  obtain ⟨z, hzC, ⟨x₁, hx₁U, hz1⟩, ⟨x₂, hx₂U, hz2⟩⟩ :=
    isPreconnected_connectedComponent (Sum.inr '' U₁) (Sum.inr '' U₂)
      (isOpen_sum_iff.mpr ⟨by simp, by rw [Set.preimage_image_eq _ Sum.inr_injective]; exact hU₁⟩) (isOpen_sum_iff.mpr ⟨by simp, by rw [Set.preimage_image_eq _ Sum.inr_injective]; exact hU₂⟩)
      (fun y hy ↦ by
        obtain ⟨x, rfl⟩ := hsub hy
        rcases hcov hy with h | h
        · exact Or.inl ⟨x, h, rfl⟩
        · exact Or.inr ⟨x, h, rfl⟩)
      (let ⟨x, hxC, hxU⟩ := h₁; ⟨Sum.inr x, hxC, x, hxU, rfl⟩)
      (let ⟨x, hxC, hxU⟩ := h₂; ⟨Sum.inr x, hxC, x, hxU, rfl⟩)
  have hx12 : x₁ = x₂ := Sum.inr.inj (hz1.trans hz2.symm)
  exact ⟨x₁, by rwa [← hz1] at hzC, hx₁U, hx12 ▸ hx₂U⟩

private theorem card_connectedComponents_sum {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [Finite (ConnectedComponents A)] [Finite (ConnectedComponents B)] :
    Nat.card (ConnectedComponents (A ⊕ B)) =
      Nat.card (ConnectedComponents A) + Nat.card (ConnectedComponents B) := by
  let toSum : ConnectedComponents (A ⊕ B) → ConnectedComponents A ⊕ ConnectedComponents B :=
    Quotient.lift
      (fun x ↦ match x with | Sum.inl a => Sum.inl (ConnectedComponents.mk a)
                            | Sum.inr b => Sum.inr (ConnectedComponents.mk b))
      (fun x y hxy ↦ by
        have heq_cc : connectedComponent x = connectedComponent y := hxy
        cases x with
        | inl a =>
          cases y with
          | inl a' =>
            change Sum.inl (ConnectedComponents.mk a) = Sum.inl (ConnectedComponents.mk a')
            congr 1
            symm
            exact ConnectedComponents.coe_eq_coe.mpr
              (connectedComponent_eq_iff_mem.mpr
                (isPreconnected_preimage_inl.subset_connectedComponent
                  (x := a) mem_connectedComponent
                  (show Sum.inl a' ∈ connectedComponent (Sum.inl a : A ⊕ B) by
                    rw [heq_cc]; exact mem_connectedComponent)))
          | inr b =>
            exfalso
            have hmem : Sum.inr b ∈ connectedComponent (Sum.inl a : A ⊕ B) := by
              rw [heq_cc]; exact mem_connectedComponent
            obtain ⟨z, _, hz1, hz2⟩ := isPreconnected_connectedComponent (range Sum.inl) (range Sum.inr)
              isOpen_range_inl isOpen_range_inr
              (fun y _ ↦ by cases y with | inl x => exact Or.inl ⟨x, rfl⟩ | inr x => exact Or.inr ⟨x, rfl⟩)
              ⟨Sum.inl a, mem_connectedComponent, a, rfl⟩ ⟨Sum.inr b, hmem, b, rfl⟩
            obtain ⟨_, rfl⟩ := hz1; obtain ⟨_, h⟩ := hz2; cases h
        | inr b =>
          cases y with
          | inl a =>
            exfalso
            have hmem : Sum.inl a ∈ connectedComponent (Sum.inr b : A ⊕ B) := by
              rw [heq_cc]; exact mem_connectedComponent
            obtain ⟨z, _, hz1, hz2⟩ := isPreconnected_connectedComponent (range Sum.inl) (range Sum.inr)
              isOpen_range_inl isOpen_range_inr
              (fun y _ ↦ by cases y with | inl x => exact Or.inl ⟨x, rfl⟩ | inr x => exact Or.inr ⟨x, rfl⟩)
              ⟨Sum.inl a, hmem, a, rfl⟩ ⟨Sum.inr b, mem_connectedComponent, b, rfl⟩
            obtain ⟨_, rfl⟩ := hz1; obtain ⟨_, h⟩ := hz2; cases h
          | inr b' =>
            change Sum.inr (ConnectedComponents.mk b) = Sum.inr (ConnectedComponents.mk b')
            congr 1
            symm
            exact ConnectedComponents.coe_eq_coe.mpr
              (connectedComponent_eq_iff_mem.mpr
                (isPreconnected_preimage_inr.subset_connectedComponent
                  (x := b) mem_connectedComponent
                  (show Sum.inr b' ∈ connectedComponent (Sum.inr b : A ⊕ B) by
                    rw [heq_cc]; exact mem_connectedComponent))))
  let invSum : ConnectedComponents A ⊕ ConnectedComponents B → ConnectedComponents (A ⊕ B)
    | Sum.inl ca => Quotient.lift (fun a ↦ ConnectedComponents.mk (Sum.inl a))
        (fun a a' h ↦ by
          have heq_cc : connectedComponent a = connectedComponent a' := h
          exact ConnectedComponents.coe_eq_coe.mpr
            ((connectedComponent_eq_iff_mem.mpr
              ((isPreconnected_connectedComponent.image Sum.inl continuous_inl.continuousOn).subset_connectedComponent
                (x := Sum.inl a) ⟨a, mem_connectedComponent, rfl⟩
                ⟨a', by rw [heq_cc]; exact mem_connectedComponent, rfl⟩)).symm)) ca
    | Sum.inr cb => Quotient.lift (fun b ↦ ConnectedComponents.mk (Sum.inr b))
        (fun b b' h ↦ by
          have heq_cc : connectedComponent b = connectedComponent b' := h
          exact ConnectedComponents.coe_eq_coe.mpr
            ((connectedComponent_eq_iff_mem.mpr
              ((isPreconnected_connectedComponent.image Sum.inr continuous_inr.continuousOn).subset_connectedComponent
                (x := Sum.inr b) ⟨b, mem_connectedComponent, rfl⟩
                ⟨b', by rw [heq_cc]; exact mem_connectedComponent, rfl⟩)).symm)) cb
  have heq : ConnectedComponents (A ⊕ B) ≃ ConnectedComponents A ⊕ ConnectedComponents B :=
    { toFun := toSum
      invFun := invSum
      left_inv := fun c ↦ by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
        cases x <;> rfl
      right_inv := fun s ↦ by
        cases s with
        | inl ca => obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe ca; rfl
        | inr cb => obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe cb; rfl }
  rw [Nat.card_congr heq]
  exact Nat.card_sum (α := ConnectedComponents A) (β := ConnectedComponents B)

private def connectedComponentsEquivOfHomeomorph {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) :
    ConnectedComponents A ≃ ConnectedComponents B where
  toFun := e.continuous.connectedComponentsMap
  invFun := e.symm.continuous.connectedComponentsMap
  left_inv c := by
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk (e.symm (e a)) = ConnectedComponents.mk a
    simp
  right_inv c := by
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk (e (e.symm b)) = ConnectedComponents.mk b
    simp

private noncomputable def homotopyEquivPUnitOfContractible.{u, v} {A : Type u} [TopologicalSpace A]
    [ContractibleSpace A] : ContinuousMap.HomotopyEquiv A PUnit.{v + 1} :=
  let he : ContinuousMap.HomotopyEquiv A Unit := (ContractibleSpace.hequiv_unit A).some
  let hp : Unit ≃ₜ PUnit.{v + 1} :=
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  he.trans hp.toHomotopyEquiv

private theorem chart_transition_contDiffOn {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {e₁ e₂ : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    (h₁ : e₁ ∈ atlas (EuclideanHalfSpace 2) M) (h₂ : e₂ ∈ atlas (EuclideanHalfSpace 2) M) :
    ContDiffOn ℝ ∞ ((𝓡∂ 2) ∘ (e₁.symm.trans e₂) ∘ (𝓡∂ 2).symm)
      ((𝓡∂ 2).symm ⁻¹' (e₁.symm.trans e₂).source ∩ range (𝓡∂ 2)) :=
  (contDiffGroupoid ∞ (𝓡∂ 2)).compatible h₁ h₂ |>.1

/-! ## Section 3: Single-point interior disk excision -/

/-- **Single-point interior disk excision**: excising a small open coordinate disk around an
interior point `p ∈ S.carrier \ S.ambientBoundary` produces a compact smooth subsurface `S₁`
avoiding `p`, preserving all interior points of `avoid`, and preserving `twiceEulerDefect`. -/
public theorem exists_subsurface_excising_interior_point.{v}
    {X : Type v} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X]
    [IsManifold 𝓘(ℝ, Plane) ∞ X]
    (S : CompactSmoothSubsurface X ∞) (p : X)
    (hp : p ∈ S.carrier \ S.ambientBoundary)
    (avoid : Finset X) (hp_avoid : p ∉ avoid) :
    ∃ S₁ : CompactSmoothSubsurface X ∞,
      S₁.carrier ⊆ S.carrier \ {p} ∧
      (∀ q ∈ avoid, q ∈ S.carrier \ S.ambientBoundary → q ∈ S₁.carrier \ S₁.ambientBoundary) ∧
      S.twiceEulerDefect = S₁.twiceEulerDefect := by
  classical
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier := S.atlas
  let _ : IsManifold (𝓡∂ 2) ∞ S.carrier := S.isManifold_carrier
  let ps : S.carrier := ⟨p, hp.1⟩
  let ch := chartAt (EuclideanHalfSpace 2) ps
  have hps_src : ps ∈ ch.source := mem_chart_source _ ps
  let c : E2 := (ch ps).1
  have hc_pos : 0 < c 0 := by
    refine lt_of_le_of_ne (ch ps).2 fun h0 ↦ hp.2 ?_
    rw [CompactSmoothSubsurface.ambientBoundary]
    exact ⟨ps, (mem_boundary_half2_iff ps).mpr h0.symm, rfl⟩
  -- Pick `r > 0` so `closedBall c (3 * r) ⊆ ch.target ∩ {0 < v 0}` and avoids `avoid`.
  have hnhd_c : ∀ᶠ v in 𝓝 c,
      0 < v 0 ∧
      ∃ hv : 0 ≤ v 0, (⟨v, hv⟩ : EuclideanHalfSpace 2) ∈ ch.target ∧
        (ch.symm ⟨v, hv⟩).val ∉ (avoid : Set X) := by
    have hcont : ContinuousAt (fun y : EuclideanHalfSpace 2 ↦ (ch.symm y).val) (ch ps) :=
      continuous_subtype_val.continuousAt.comp
        (ch.continuousOn_symm.continuousAt (ch.open_target.mem_nhds (ch.map_source hps_src)))
    have h1 : (fun y : EuclideanHalfSpace 2 ↦ (ch.symm y).val) ⁻¹' (avoid : Set X)ᶜ ∈ 𝓝 (ch ps) :=
      hcont.preimage_mem_nhds (avoid.finite_toSet.isClosed.isOpen_compl.mem_nhds (by
        simpa [ch.left_inv hps_src] using hp_avoid))
    have h2 : ch.target ∈ 𝓝 (ch ps) := ch.open_target.mem_nhds (ch.map_source hps_src)
    rw [nhds_induced] at h1 h2
    obtain ⟨U₁, hU₁, hU₁_sub⟩ := Filter.mem_comap.mp h1
    obtain ⟨U₂, hU₂, hU₂_sub⟩ := Filter.mem_comap.mp h2
    filter_upwards [isOpen_posHalf.mem_nhds hc_pos, hU₁, hU₂] with v hvpos hv1 hv2
    exact ⟨hvpos, hvpos.le, hU₂_sub hv2, hU₁_sub hv1⟩
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hnhd_c
  let r : ℝ := δ / 4
  have hr : 0 < r := by positivity
  have hcl_prop : ∀ v ∈ closedBall c (3 * r),
      0 < v 0 ∧
      ∃ hv : 0 ≤ v 0, (⟨v, hv⟩ : EuclideanHalfSpace 2) ∈ ch.target ∧
        (ch.symm ⟨v, hv⟩).val ∉ (avoid : Set X) := fun v hv ↦
    hδ_sub (by rw [mem_closedBall] at hv; dsimp only [r] at hv; linarith)
  -- Interior open partial homeomorphism `eInt : S.carrier ⇄ E2` with target `ball c (3 * r)`.
  let W_3r : Set S.carrier := {x | x ∈ ch.source ∧ (ch x).1 ∈ ball c (3 * r)}
  have hW3r_open : IsOpen W_3r :=
    ch.continuousOn.isOpen_inter_preimage ch.open_source
      (isOpen_ball.preimage continuous_subtype_val)
  let eInt : OpenPartialHomeomorph S.carrier E2 :=
    { toFun := fun x ↦ (ch x).1
      invFun := fun v ↦ if hv : v ∈ ball c (3 * r) then
          ch.symm ⟨v, (hcl_prop v (ball_subset_closedBall hv)).1.le⟩
        else ps
      source := W_3r
      target := ball c (3 * r)
      map_source' := fun _ hx ↦ hx.2
      map_target' := fun v hv ↦ by
        obtain ⟨hpos, _, hvtgt, _⟩ := hcl_prop v (ball_subset_closedBall hv)
        change (if h : v ∈ ball c (3 * r) then ch.symm ⟨v, hpos.le⟩ else ps) ∈ W_3r
        rw [dite_eq_left hv]
        exact ⟨ch.map_target hvtgt, by rw [ch.right_inv hvtgt]; exact hv⟩
      left_inv' := fun x hx ↦ by
        change (if h : (ch x).1 ∈ ball c (3 * r) then
          ch.symm ⟨(ch x).1, (hcl_prop _ (ball_subset_closedBall h)).1.le⟩ else ps) = x
        rw [dite_eq_left hx.2]
        exact ch.left_inv hx.1
      right_inv' := fun v hv ↦ by
        obtain ⟨hpos, _, hvtgt, _⟩ := hcl_prop v (ball_subset_closedBall hv)
        change (ch (if h : v ∈ ball c (3 * r) then ch.symm ⟨v, hpos.le⟩ else ps)).1 = v
        rw [dite_eq_left hv, ch.right_inv hvtgt]
      open_source := hW3r_open
      open_target := isOpen_ball
      continuousOn_toFun := continuous_subtype_val.comp_continuousOn (ch.continuousOn.mono fun _ h ↦ h.1)
      continuousOn_invFun := by
        intro v hv
        refine ContinuousAt.continuousWithinAt ?_
        obtain ⟨hpos, _, hvtgt, _⟩ := hcl_prop v (ball_subset_closedBall hv)
        have hval : (if h : v ∈ ball c (3 * r) then
            ch.symm ⟨v, (hcl_prop v (ball_subset_closedBall h)).1.le⟩ else ps) =
            ch.symm ⟨v, hpos.le⟩ := dite_eq_left hv
        rw [ContinuousAt, hval]
        intro s hs
        have hpre : ch.symm ⁻¹' s ∈ 𝓝 (⟨v, hpos.le⟩ : EuclideanHalfSpace 2) :=
          (ch.continuousOn_symm.continuousAt (ch.open_target.mem_nhds hvtgt)).preimage_mem_nhds hs
        rw [nhds_induced] at hpre
        obtain ⟨U, hU, hU_sub⟩ := Filter.mem_comap.mp hpre
        rw [Filter.mem_map]
        refine Filter.mem_of_superset (Filter.inter_mem (isOpen_ball.mem_nhds hv) hU) ?_
        rintro z ⟨hz, hzU⟩
        change (if h : z ∈ ball c (3 * r) then
          ch.symm ⟨z, (hcl_prop z (ball_subset_closedBall h)).1.le⟩ else ps) ∈ s
        rw [dite_eq_left hz]
        exact hU_sub hzU }
  have heInt_ps : ps ∈ eInt.source :=
    ⟨hps_src, mem_ball_self (by positivity : 0 < 3 * r)⟩
  -- Key properties of `B_S`, `clB_S`, `sph_S`, `W_2r`.
  let B_S : Set S.carrier := eInt.symm '' ball c r
  let clB_S : Set S.carrier := eInt.symm '' closedBall c r
  let sph_S : Set S.carrier := eInt.symm '' sphere c r
  let W_2r : Set S.carrier := eInt.symm '' ball c (2 * r)
  have hsub_r : ball c r ⊆ eInt.target := ball_subset_ball (by linarith)
  have hsub_clr : closedBall c r ⊆ eInt.target := closedBall_subset_ball (by linarith)
  have hsub_2r : ball c (2 * r) ⊆ eInt.target := ball_subset_ball (by linarith)
  have hsub_h2r : closedBall c (r / 2) ⊆ eInt.target := closedBall_subset_ball (by linarith)
  have hB_S_open : IsOpen B_S := eInt.isOpen_image_symm_of_subset_target isOpen_ball hsub_r
  have hW2r_open : IsOpen W_2r := eInt.isOpen_image_symm_of_subset_target isOpen_ball hsub_2r
  have hclB_S_closed : IsClosed clB_S :=
    ((isCompact_closedBall c r).image_of_continuousOn (eInt.continuousOn_symm.mono hsub_clr)).isClosed
  have hsph_S_closed : IsClosed sph_S :=
    ((isCompact_sphere c r).image_of_continuousOn
      (eInt.continuousOn_symm.mono (sphere_subset_closedBall.trans hsub_clr))).isClosed
  have hclHr_closed : IsClosed (eInt.symm '' closedBall c (r / 2)) :=
    ((isCompact_closedBall c (r / 2)).image_of_continuousOn
      (eInt.continuousOn_symm.mono hsub_h2r)).isClosed
  have hW3r_int : ∀ x ∈ W_3r, x.val ∈ S.carrier \ S.ambientBoundary := by
    intro x hx
    refine ⟨x.2, fun hbdry ↦ ?_⟩
    obtain ⟨q, hq, hqe⟩ : ∃ q ∈ S.boundary, q.val = x.val := by
      simpa [CompactSmoothSubsurface.ambientBoundary] using hbdry
    rw [Subtype.ext hqe] at hq
    have hnot_int : ¬ (𝓡∂ 2).IsInteriorPoint x :=
      (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint (I := 𝓡∂ 2) x).mp hq
    apply hnot_int
    rw [ch.isInteriorPoint_iff_mem_interior_range (I := 𝓡∂ 2) hx.1, range_half2, mem_interior_half2]
    exact (hcl_prop (ch x).1 (ball_subset_closedBall hx.2)).1
  have hB_S_sub_W3r : B_S ⊆ W_3r := fun _ ⟨v, hv, hve⟩ ↦ hve ▸ eInt.map_target (hsub_r hv)
  have hsph_sub_W3r : sph_S ⊆ W_3r := fun _ ⟨v, hv, hve⟩ ↦
    hve ▸ eInt.map_target (hsub_clr (sphere_subset_closedBall hv))
  have hW2r_sub_W3r : W_2r ⊆ W_3r := fun _ ⟨v, hv, hve⟩ ↦ hve ▸ eInt.map_target (hsub_2r hv)
  -- `B_X := Subtype.val '' B_S` is open in `X`.
  let B_X : Set X := Subtype.val '' B_S
  have hB_X_open : IsOpen B_X := by
    obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hB_S_open
    have heq : B_X = U ∩ (S.carrier \ S.ambientBoundary) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨show x ∈ Subtype.val ⁻¹' U from hU_eq ▸ hx, hW3r_int x (hB_S_sub_W3r hx)⟩
      · rintro ⟨hyU, hyS, _⟩
        exact ⟨⟨y, hyS⟩, hU_eq ▸ hyU, rfl⟩
    rw [heq]; exact hU_open.inter (isOpen_carrier_sdiff_ambientBoundary S)
  let C₁ : Set X := S.carrier \ B_X
  have hC₁_comp : IsCompact C₁ := S.isCompact_carrier.diff hB_X_open
  -- Canonical homeomorphism `eC₁ : ↥C₁ ≃ₜ ↥(B_Sᶜ : Set S.carrier)`.
  let eC₁ : ↥C₁ ≃ₜ ↥(B_Sᶜ : Set S.carrier) :=
    { toFun := fun x ↦ ⟨⟨x.val, x.2.1⟩, fun hxB ↦ x.2.2 ⟨⟨x.val, x.2.1⟩, hxB, rfl⟩⟩
      invFun := fun y ↦ ⟨y.val.val, y.val.2, fun ⟨z, hz, hze⟩ ↦ y.2 (by rwa [← Subtype.ext hze])⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have heInt_not_B : ∀ x ∈ W_3r, x ∉ B_S ↔ r ≤ ‖eInt x - c‖ := by
    intro x hx; constructor
    · intro hnot
      by_contra hlt; push Not at hlt
      exact hnot ⟨eInt x, by simpa [mem_ball, dist_eq_norm] using hlt, eInt.left_inv hx⟩
    · rintro hge ⟨v, hv, hve⟩
      have h1 : eInt x = v := by rw [← hve, eInt.right_inv (hsub_r hv)]
      rw [h1] at hge
      have h2 : ‖v - c‖ < r := by simpa [mem_ball, dist_eq_norm] using hv
      linarith
  have heInt_sph : ∀ x ∈ W_3r, x ∈ sph_S ↔ ‖eInt x - c‖ = r := by
    intro x hx; constructor
    · rintro ⟨v, hv, hve⟩
      have h1 : eInt x = v := by rw [← hve, eInt.right_inv (hsub_clr (sphere_subset_closedBall hv))]
      rw [h1]; simpa [mem_sphere, dist_eq_norm] using hv
    · intro heq
      exact ⟨eInt x, by simpa [mem_sphere, dist_eq_norm] using heq, eInt.left_inv hx⟩
  -- For every point `x : ↥C₁`, construct a smooth chart `cChart x`.
  have hchart_data : ∀ x : ↥C₁,
      ∃ (e : OpenPartialHomeomorph ↥C₁ (EuclideanHalfSpace 2)),
        x ∈ e.source ∧
        ((eC₁ x).val ∉ sph_S →
          let cs := S.atlas.chartAt (eC₁ x).val
          e.source = (fun y : ↥C₁ ↦ (eC₁ y).val) ⁻¹' (cs.source ∩ clB_Sᶜ) ∧
          e.target = cs.target ∩ cs.symm ⁻¹' clB_Sᶜ ∧
          (∀ y ∈ e.source, e y = cs (eC₁ y).val) ∧
          (∀ w ∈ e.target, (eC₁ (e.symm w)).val = cs.symm w)) ∧
        ((eC₁ x).val ∈ sph_S →
          ∃ Ψ : OpenPartialHomeomorph E2 E2,
            ContDiffOn ℝ ∞ Ψ Ψ.source ∧
            ContDiffOn ℝ ∞ Ψ.symm Ψ.target ∧
            (∀ v ∈ Ψ.source, 0 ≤ (Ψ v) 0 ↔ r ≤ ‖v - c‖) ∧
            e.source = (fun y : ↥C₁ ↦ (eC₁ y).val) ⁻¹' (W_2r ∩ eInt ⁻¹' Ψ.source) ∧
            e.target = (fun w : EuclideanHalfSpace 2 ↦ w.1) ⁻¹' (Ψ.target ∩ Ψ.symm ⁻¹' ball c (2 * r)) ∧
            (∀ y ∈ e.source, (e y).1 = Ψ (eInt (eC₁ y).val)) ∧
            (∀ w ∈ e.target, (eC₁ (e.symm w)).val = eInt.symm (Ψ.symm w.1))) := by
    intro x
    by_cases hx : (eC₁ x).val ∈ sph_S
    · have hxW : (eC₁ x).val ∈ W_3r := hsph_sub_W3r hx
      have hnorm_x : ‖eInt (eC₁ x).val - c‖ = r := (heInt_sph _ hxW).mp hx
      obtain ⟨Ψ, hv₀_src, _, hΨ_smooth, hΨ_inv_smooth, _, hΨ_half⟩ :=
        exists_annulus_boundary_chart c (eInt (eC₁ x).val) hr hnorm_x
      let srcB : Set ↥C₁ := (fun y : ↥C₁ ↦ (eC₁ y).val) ⁻¹' (W_2r ∩ eInt ⁻¹' Ψ.source)
      let tgtB : Set (EuclideanHalfSpace 2) :=
        (fun w : EuclideanHalfSpace 2 ↦ w.1) ⁻¹' (Ψ.target ∩ Ψ.symm ⁻¹' ball c (2 * r))
      have hsrcB_open : IsOpen srcB :=
        ((eInt.continuousOn.mono hW2r_sub_W3r).isOpen_inter_preimage hW2r_open Ψ.open_source).preimage
          (continuous_subtype_val.comp eC₁.continuous)
      have htgtB_open : IsOpen tgtB :=
        (Ψ.continuousOn_symm.isOpen_inter_preimage Ψ.open_target isOpen_ball).preimage
          continuous_subtype_val
      have hmap_src : ∀ y ∈ srcB, 0 ≤ (Ψ (eInt (eC₁ y).val)) 0 := fun y hy ↦
        (hΨ_half _ hy.2).mpr ((heInt_not_B _ (hW2r_sub_W3r hy.1)).mp (eC₁ y).2)
      let toF : ↥C₁ → EuclideanHalfSpace 2 := fun y ↦
        if hy : y ∈ srcB then ⟨Ψ (eInt (eC₁ y).val), hmap_src y hy⟩ else 0
      let invF : EuclideanHalfSpace 2 → ↥C₁ := fun w ↦
        if hw : w ∈ tgtB then
          eC₁.symm ⟨eInt.symm (Ψ.symm w.1), by
            have hmem : eInt.symm (Ψ.symm w.1) ∈ W_3r := eInt.map_target (hsub_2r hw.2)
            change eInt.symm (Ψ.symm w.1) ∉ B_S
            rw [heInt_not_B _ hmem, eInt.right_inv (hsub_2r hw.2)]
            exact (hΨ_half _ (Ψ.map_target hw.1)).mp (by rw [Ψ.right_inv hw.1]; exact w.2)⟩
        else x
      let eB : OpenPartialHomeomorph ↥C₁ (EuclideanHalfSpace 2) :=
        { toFun := toF
          invFun := invF
          source := srcB
          target := tgtB
          map_source' := fun y hy ↦ by
            simp only [toF, dite_eq_left hy, tgtB, mem_preimage, mem_inter_iff]
            refine ⟨Ψ.map_source hy.2, ?_⟩
            rw [Ψ.left_inv hy.2]
            obtain ⟨v, hv, hve⟩ := hy.1
            rw [← hve, eInt.right_inv (hsub_2r hv)]; exact hv
          map_target' := fun w hw ↦ by
            simp only [invF, dite_eq_left hw, srcB, mem_preimage, mem_inter_iff,
              eC₁.apply_symm_apply]
            refine ⟨⟨Ψ.symm w.1, hw.2, rfl⟩, ?_⟩
            rw [eInt.right_inv (hsub_2r hw.2)]
            exact Ψ.map_target hw.1
          left_inv' := fun y hy ↦ by
            have hwy : toF y ∈ tgtB := by
              simp only [toF, dite_eq_left hy, tgtB, mem_preimage, mem_inter_iff]
              refine ⟨Ψ.map_source hy.2, ?_⟩
              rw [Ψ.left_inv hy.2]
              obtain ⟨v, hv, hve⟩ := hy.1
              rw [← hve, eInt.right_inv (hsub_2r hv)]; exact hv
            dsimp only [toF] at hwy
            rw [dite_eq_left hy] at hwy
            dsimp only [invF, toF]
            rw [dite_eq_left hy, dite_eq_left hwy]
            apply eC₁.injective; apply Subtype.ext
            simp only [eC₁.apply_symm_apply]
            rw [Ψ.left_inv hy.2, eInt.left_inv (hW2r_sub_W3r hy.1)]
          right_inv' := fun w hw ↦ by
            have hyw : invF w ∈ srcB := by
              simp only [invF, dite_eq_left hw, srcB, mem_preimage, mem_inter_iff,
                eC₁.apply_symm_apply]
              refine ⟨⟨Ψ.symm w.1, hw.2, rfl⟩, ?_⟩
              rw [eInt.right_inv (hsub_2r hw.2)]
              exact Ψ.map_target hw.1
            apply Subtype.ext
            simp only [toF, dite_eq_left hyw]
            simp only [invF, dite_eq_left hw, eC₁.apply_symm_apply,
              eInt.right_inv (hsub_2r hw.2), Ψ.right_inv hw.1]
          open_source := hsrcB_open
          open_target := htgtB_open
          continuousOn_toFun := by
            intro y hy
            refine ContinuousAt.continuousWithinAt ?_
            have hcont : ContinuousAt (fun z : ↥C₁ ↦ Ψ (eInt (eC₁ z).val)) y :=
              (Ψ.continuousOn.continuousAt (Ψ.open_source.mem_nhds hy.2)).comp
                (f := fun z : ↥C₁ ↦ eInt (eC₁ z).val)
                ((eInt.continuousOn.continuousAt (hW3r_open.mem_nhds (hW2r_sub_W3r hy.1))).comp
                  (f := fun z : ↥C₁ ↦ (eC₁ z).val)
                  (continuous_subtype_val.comp eC₁.continuous).continuousAt)
            exact (⟨rfl⟩ : Topology.IsInducing (Subtype.val : EuclideanHalfSpace 2 → E2)).continuousAt_iff.mpr
              (hcont.congr (Filter.eventually_of_mem (hsrcB_open.mem_nhds hy) fun z hz ↦ by
                change Ψ (eInt (eC₁ z).val) = (toF z).1
                simp only [toF, dite_eq_left hz]))
          continuousOn_invFun := by
            intro w hw
            refine ContinuousAt.continuousWithinAt ?_
            have hcont_val : ContinuousAt (fun z : EuclideanHalfSpace 2 ↦ (invF z).val) w := by
              have hbase : ContinuousAt (fun z : EuclideanHalfSpace 2 ↦ (eInt.symm (Ψ.symm z.1)).val) w :=
                continuous_subtype_val.continuousAt.comp
                  (f := fun z : EuclideanHalfSpace 2 ↦ eInt.symm (Ψ.symm z.1))
                  ((eInt.continuousOn_symm.continuousAt (isOpen_ball.mem_nhds (hsub_2r hw.2))).comp
                    (f := fun z : EuclideanHalfSpace 2 ↦ Ψ.symm z.1)
                    ((Ψ.continuousOn_symm.continuousAt (Ψ.open_target.mem_nhds hw.1)).comp
                      (f := fun z : EuclideanHalfSpace 2 ↦ z.1)
                      continuous_subtype_val.continuousAt))
              exact hbase.congr (Filter.eventually_of_mem (htgtB_open.mem_nhds hw) fun z hz ↦ by
                change (eInt.symm (Ψ.symm z.1)).val = (invF z).val
                simp only [invF, dite_eq_left hz]
                rfl)
            exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hcont_val }
      refine ⟨eB, ?_, fun hnot ↦ absurd hx hnot, fun _ ↦
        ⟨Ψ, hΨ_smooth, hΨ_inv_smooth, hΨ_half, rfl, rfl,
          fun y hy ↦ by simp [eB, toF, hy],
          fun w hw ↦ by simp [eB, invF, hw]⟩⟩
      refine ⟨⟨eInt (eC₁ x).val, by simpa [hnorm_x, mem_ball, dist_eq_norm] using (by linarith : r < 2 * r),
        eInt.left_inv hxW⟩, hv₀_src⟩
    · let cs := S.atlas.chartAt (eC₁ x).val
      have hx_not_clB : (eC₁ x).val ∉ clB_S := fun hmem ↦ by
        obtain ⟨v, hv, hve⟩ := hmem
        rcases lt_or_eq_of_le (by simpa [mem_closedBall, dist_eq_norm] using hv : ‖v - c‖ ≤ r) with hlt | heq
        · exact (eC₁ x).2 ⟨v, by simpa [mem_ball, dist_eq_norm] using hlt, hve⟩
        · exact hx ⟨v, by simpa [mem_sphere, dist_eq_norm] using heq, hve⟩
      let srcA : Set ↥C₁ := (fun y : ↥C₁ ↦ (eC₁ y).val) ⁻¹' (cs.source ∩ clB_Sᶜ)
      let tgtA : Set (EuclideanHalfSpace 2) := cs.target ∩ cs.symm ⁻¹' clB_Sᶜ
      have hsrcA_open : IsOpen srcA :=
        (cs.open_source.inter hclB_S_closed.isOpen_compl).preimage
          (continuous_subtype_val.comp eC₁.continuous)
      have htgtA_open : IsOpen tgtA :=
        cs.continuousOn_symm.isOpen_inter_preimage cs.open_target hclB_S_closed.isOpen_compl
      let invF : EuclideanHalfSpace 2 → ↥C₁ := fun w ↦
        if hw : w ∈ tgtA then
          eC₁.symm ⟨cs.symm w, fun ⟨v, hv, hve⟩ ↦ hw.2 ⟨v, ball_subset_closedBall hv, hve⟩⟩
        else x
      let eA : OpenPartialHomeomorph ↥C₁ (EuclideanHalfSpace 2) :=
        { toFun := fun y ↦ cs (eC₁ y).val
          invFun := invF
          source := srcA
          target := tgtA
          map_source' := fun y hy ↦ ⟨cs.map_source hy.1, by
            change cs.symm (cs (eC₁ y).val) ∉ clB_S
            rw [cs.left_inv hy.1]; exact hy.2⟩
          map_target' := fun w hw ↦ by
            simp only [invF, dite_eq_left hw, srcA, mem_preimage, mem_inter_iff,
              eC₁.apply_symm_apply]
            exact ⟨cs.map_target hw.1, hw.2⟩
          left_inv' := fun y hy ↦ by
            have hwy : cs (eC₁ y).val ∈ tgtA :=
              ⟨cs.map_source hy.1, by
                change cs.symm (cs (eC₁ y).val) ∉ clB_S
                rw [cs.left_inv hy.1]; exact hy.2⟩
            simp only [invF, dite_eq_left hwy]
            apply eC₁.injective; apply Subtype.ext
            simp only [eC₁.apply_symm_apply]
            exact cs.left_inv hy.1
          right_inv' := fun w hw ↦ by
            simp only [invF, dite_eq_left hw, eC₁.apply_symm_apply]
            exact cs.right_inv hw.1
          open_source := hsrcA_open
          open_target := htgtA_open
          continuousOn_toFun :=
            cs.continuousOn.comp (continuous_subtype_val.comp eC₁.continuous).continuousOn
              (fun _ h ↦ h.1)
          continuousOn_invFun := by
            intro w hw
            refine ContinuousAt.continuousWithinAt ?_
            have hcont_val : ContinuousAt (fun z : EuclideanHalfSpace 2 ↦ (invF z).val) w :=
              (continuous_subtype_val.continuousAt.comp
                (cs.continuousOn_symm.continuousAt (cs.open_target.mem_nhds hw.1))).congr
                (Filter.eventually_of_mem (htgtA_open.mem_nhds hw) fun z hz ↦ by
                  change (cs.symm z).val = (invF z).val
                  simp only [invF, dite_eq_left hz]
                  rfl)
            exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hcont_val }
      exact ⟨eA, ⟨mem_chart_source _ _, hx_not_clB⟩,
        fun _ ↦ ⟨rfl, rfl, fun _ _ ↦ rfl, fun w hw ↦ by
          change (eC₁ (invF w)).val = cs.symm w
          have hw' : w ∈ tgtA := hw
          simp only [invF, dite_eq_left hw', eC₁.apply_symm_apply]⟩,
        fun hmem ↦ absurd hmem hx⟩
  choose cChart hcMem hcA hcB using hchart_data
  let A₁ : ChartedSpace (EuclideanHalfSpace 2) ↥C₁ :=
    { atlas := range cChart
      chartAt := cChart
      mem_chart_source := hcMem
      chart_mem_atlas := fun x ↦ mem_range_self x }
  let _ := A₁
  -- Smoothness of `eInt` and `eInt.symm`.
  have htr_ch_symm : ∀ (y : S.carrier),
      ContDiffOn ℝ ∞ ((𝓡∂ 2) ∘ (S.atlas.chartAt y) ∘ ch.symm ∘ (𝓡∂ 2).symm)
        ((𝓡∂ 2).symm ⁻¹' (ch.target ∩ ch.symm ⁻¹' (S.atlas.chartAt y).source) ∩ range (𝓡∂ 2)) :=
    fun y ↦ chart_transition_contDiffOn
      (S.atlas.chart_mem_atlas ps) (S.atlas.chart_mem_atlas y)
  have htr_ch_fwd : ∀ (y : S.carrier),
      ContDiffOn ℝ ∞ ((𝓡∂ 2) ∘ ch ∘ (S.atlas.chartAt y).symm ∘ (𝓡∂ 2).symm)
        ((𝓡∂ 2).symm ⁻¹' ((S.atlas.chartAt y).target ∩ (S.atlas.chartAt y).symm ⁻¹' ch.source) ∩ range (𝓡∂ 2)) :=
    fun y ↦ chart_transition_contDiffOn
      (S.atlas.chart_mem_atlas y) (S.atlas.chart_mem_atlas ps)
  -- `IsManifold (𝓡∂ 2) ∞ ↥C₁`.
  have hM₁ : IsManifold (𝓡∂ 2) ∞ ↥C₁ := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
    let D := (𝓡∂ 2).symm ⁻¹' ((cChart x₁).symm.trans (cChart x₂)).source ∩ range (𝓡∂ 2)
    by_cases h1 : (eC₁ x₁).val ∈ sph_S <;> by_cases h2 : (eC₁ x₂).val ∈ sph_S
    · obtain ⟨Ψ₁, _, hΨ₁i, _, _, hT₁, _, hI₁⟩ := hcB x₁ h1
      obtain ⟨Ψ₂, hΨ₂, _, _, hS₂, _, hF₂, _⟩ := hcB x₂ h2
      have hmaps : MapsTo Ψ₁.symm D Ψ₂.source := fun z hz ↦ by
        have hrr : ((𝓡∂ 2).symm z).1 = z := (𝓡∂ 2).right_inv hz.2
        have hz1 : (𝓡∂ 2).symm z ∈ (cChart x₁).target := by
          simpa only [OpenPartialHomeomorph.symm_symm] using hz.1.1
        have hz2 : (cChart x₁).symm ((𝓡∂ 2).symm z) ∈ (cChart x₂).source := hz.1.2
        have hz1' := hz1; rw [hT₁] at hz1'; rw [hS₂] at hz2
        have hball : Ψ₁.symm z ∈ ball c (2 * r) := by
          have : Ψ₁.symm ((𝓡∂ 2).symm z).1 ∈ ball c (2 * r) := hz1'.2
          rwa [hrr] at this
        have h2' : (eC₁ ((cChart x₁).symm ((𝓡∂ 2).symm z))).val ∈ eInt ⁻¹' Ψ₂.source := hz2.2
        rw [hI₁ _ hz1, hrr] at h2'
        change eInt (eInt.symm (Ψ₁.symm z)) ∈ Ψ₂.source at h2'
        rwa [eInt.right_inv (hsub_2r hball)] at h2'
      have htgt : D ⊆ Ψ₁.target := fun z hz ↦ by
        have hrr : ((𝓡∂ 2).symm z).1 = z := (𝓡∂ 2).right_inv hz.2
        have hz1 : (𝓡∂ 2).symm z ∈ (cChart x₁).target := by
          simpa only [OpenPartialHomeomorph.symm_symm] using hz.1.1
        rw [hT₁] at hz1
        have : ((𝓡∂ 2).symm z).1 ∈ Ψ₁.target := hz1.1
        rwa [hrr] at this
      exact (hΨ₂.comp (hΨ₁i.mono htgt) hmaps).congr fun z hz ↦ by
        have hrr : ((𝓡∂ 2).symm z).1 = z := (𝓡∂ 2).right_inv hz.2
        have hz1 : (𝓡∂ 2).symm z ∈ (cChart x₁).target := by
          simpa only [OpenPartialHomeomorph.symm_symm] using hz.1.1
        have hz2 : (cChart x₁).symm ((𝓡∂ 2).symm z) ∈ (cChart x₂).source := hz.1.2
        have hz1' := hz1; rw [hT₁] at hz1'
        have hball : Ψ₁.symm z ∈ ball c (2 * r) := by
          have : Ψ₁.symm ((𝓡∂ 2).symm z).1 ∈ ball c (2 * r) := hz1'.2
          rwa [hrr] at this
        change (cChart x₂ ((cChart x₁).symm ((𝓡∂ 2).symm z))).1 = Ψ₂ (Ψ₁.symm z)
        rw [hF₂ _ hz2, hI₁ _ hz1, hrr, eInt.right_inv (hsub_2r hball)]
    · obtain ⟨Ψ₁, _, hΨ₁i, _, _, hT₁, _, hI₁⟩ := hcB x₁ h1
      obtain ⟨hS₂, _, hF₂, _⟩ := hcA x₂ h2
      have hmaps : MapsTo Ψ₁.symm D
          ((𝓡∂ 2).symm ⁻¹' (ch.target ∩ ch.symm ⁻¹' (S.atlas.chartAt (eC₁ x₂).val).source) ∩ range (𝓡∂ 2)) :=
        fun z hz ↦ by
          have hrr : ((𝓡∂ 2).symm z).1 = z := (𝓡∂ 2).right_inv hz.2
          have hz1 : (𝓡∂ 2).symm z ∈ (cChart x₁).target := by
            simpa only [OpenPartialHomeomorph.symm_symm] using hz.1.1
          have hz2 : (cChart x₁).symm ((𝓡∂ 2).symm z) ∈ (cChart x₂).source := hz.1.2
          have hz1' := hz1; rw [hT₁] at hz1'; rw [hS₂] at hz2
          have hball : Ψ₁.symm z ∈ ball c (2 * r) := by
            have : Ψ₁.symm ((𝓡∂ 2).symm z).1 ∈ ball c (2 * r) := hz1'.2
            rwa [hrr] at this
          obtain ⟨hpos, _, hvtgt, _⟩ := hcl_prop _ (ball_subset_closedBall (hsub_2r hball))
          have hsymm_eq : (𝓡∂ 2).symm (Ψ₁.symm z) = ⟨Ψ₁.symm z, hpos.le⟩ :=
            Subtype.ext ((𝓡∂ 2).right_inv (by rw [range_half2]; exact hpos.le))
          refine ⟨⟨by rw [hsymm_eq]; exact hvtgt, ?_⟩, by rw [range_half2]; exact hpos.le⟩
          have hval : (eC₁ ((cChart x₁).symm ((𝓡∂ 2).symm z))).val ∈ (S.atlas.chartAt (eC₁ x₂).val).source := hz2.1
          rw [hI₁ _ hz1, hrr] at hval
          have heq_ch : eInt.symm (Ψ₁.symm z) = ch.symm ((𝓡∂ 2).symm (Ψ₁.symm z)) := by
            rw [hsymm_eq]; change (if h : _ then _ else _) = _; rw [dite_eq_left (hsub_2r hball)]
          change ch.symm ((𝓡∂ 2).symm (Ψ₁.symm z)) ∈ (S.atlas.chartAt (eC₁ x₂).val).source
          rwa [← heq_ch]
      have htgt : D ⊆ Ψ₁.target := fun z hz ↦ by
        have hrr : ((𝓡∂ 2).symm z).1 = z := (𝓡∂ 2).right_inv hz.2
        have hz1 : (𝓡∂ 2).symm z ∈ (cChart x₁).target := by
          simpa only [OpenPartialHomeomorph.symm_symm] using hz.1.1
        rw [hT₁] at hz1
        have : ((𝓡∂ 2).symm z).1 ∈ Ψ₁.target := hz1.1
        rwa [hrr] at this
      exact ((htr_ch_symm (eC₁ x₂).val).comp (hΨ₁i.mono htgt) hmaps).congr fun z hz ↦ by
        have hrr : ((𝓡∂ 2).symm z).1 = z := (𝓡∂ 2).right_inv hz.2
        have hz1 : (𝓡∂ 2).symm z ∈ (cChart x₁).target := by
          simpa only [OpenPartialHomeomorph.symm_symm] using hz.1.1
        have hz2 : (cChart x₁).symm ((𝓡∂ 2).symm z) ∈ (cChart x₂).source := hz.1.2
        have hz1' := hz1; rw [hT₁] at hz1'
        have hball : Ψ₁.symm z ∈ ball c (2 * r) := by
          have : Ψ₁.symm ((𝓡∂ 2).symm z).1 ∈ ball c (2 * r) := hz1'.2
          rwa [hrr] at this
        obtain ⟨hpos, _, _, _⟩ := hcl_prop _ (ball_subset_closedBall (hsub_2r hball))
        have hsymm_eq : (𝓡∂ 2).symm (Ψ₁.symm z) = ⟨Ψ₁.symm z, hpos.le⟩ :=
          Subtype.ext ((𝓡∂ 2).right_inv (by rw [range_half2]; exact hpos.le))
        have heq_ch : eInt.symm (Ψ₁.symm z) = ch.symm ((𝓡∂ 2).symm (Ψ₁.symm z)) := by
          rw [hsymm_eq]; change (if h : _ then _ else _) = _; rw [dite_eq_left (hsub_2r hball)]
        change (cChart x₂ ((cChart x₁).symm ((𝓡∂ 2).symm z))).1 =
          ((S.atlas.chartAt (eC₁ x₂).val) (ch.symm ((𝓡∂ 2).symm (Ψ₁.symm z)))).1
        rw [hF₂ _ hz2, hI₁ _ hz1, hrr, heq_ch]
    · obtain ⟨_, hT₁, _, hI₁⟩ := hcA x₁ h1
      obtain ⟨Ψ₂, hΨ₂, _, _, hS₂, _, hF₂, _⟩ := hcB x₂ h2
      have hDsub : D ⊆ (𝓡∂ 2).symm ⁻¹'
          ((S.atlas.chartAt (eC₁ x₁).val).target ∩ (S.atlas.chartAt (eC₁ x₁).val).symm ⁻¹' ch.source) ∩ range (𝓡∂ 2) :=
        fun z hz ↦ by
          have hz1 : (𝓡∂ 2).symm z ∈ (cChart x₁).target := by
            simpa only [OpenPartialHomeomorph.symm_symm] using hz.1.1
          have hz2 : (cChart x₁).symm ((𝓡∂ 2).symm z) ∈ (cChart x₂).source := hz.1.2
          have hz1' := hz1; rw [hT₁] at hz1'; rw [hS₂] at hz2
          exact ⟨⟨hz1'.1, by
            change ((S.atlas.chartAt (eC₁ x₁).val).symm ((𝓡∂ 2).symm z)) ∈ ch.source
            rw [← hI₁ _ hz1]; exact (hW2r_sub_W3r hz2.1).1⟩, hz.2⟩
      have hmaps : MapsTo ((𝓡∂ 2) ∘ ch ∘ (S.atlas.chartAt (eC₁ x₁).val).symm ∘ (𝓡∂ 2).symm) D Ψ₂.source :=
        fun z hz ↦ by
          have hz1 : (𝓡∂ 2).symm z ∈ (cChart x₁).target := by
            simpa only [OpenPartialHomeomorph.symm_symm] using hz.1.1
          have hz2 : (cChart x₁).symm ((𝓡∂ 2).symm z) ∈ (cChart x₂).source := hz.1.2
          rw [hS₂] at hz2
          have h2' : (eC₁ ((cChart x₁).symm ((𝓡∂ 2).symm z))).val ∈ eInt ⁻¹' Ψ₂.source := hz2.2
          rwa [hI₁ _ hz1] at h2'
      exact (hΨ₂.comp ((htr_ch_fwd (eC₁ x₁).val).mono hDsub) hmaps).congr fun z hz ↦ by
        have hz1 : (𝓡∂ 2).symm z ∈ (cChart x₁).target := by
          simpa only [OpenPartialHomeomorph.symm_symm] using hz.1.1
        have hz2 : (cChart x₁).symm ((𝓡∂ 2).symm z) ∈ (cChart x₂).source := hz.1.2
        change (cChart x₂ ((cChart x₁).symm ((𝓡∂ 2).symm z))).1 =
          Ψ₂ (ch ((S.atlas.chartAt (eC₁ x₁).val).symm ((𝓡∂ 2).symm z))).1
        rw [hF₂ _ hz2, hI₁ _ hz1]; rfl
    · obtain ⟨_, hT₁, _, hI₁⟩ := hcA x₁ h1
      obtain ⟨hS₂, _, hF₂, _⟩ := hcA x₂ h2
      have hcomp := chart_transition_contDiffOn
        (S.atlas.chart_mem_atlas (eC₁ x₁).val) (S.atlas.chart_mem_atlas (eC₁ x₂).val)
      exact (hcomp.mono fun z hz ↦ by
        have hz1 : (𝓡∂ 2).symm z ∈ (cChart x₁).target := by
          simpa only [OpenPartialHomeomorph.symm_symm] using hz.1.1
        have hz2 : (cChart x₁).symm ((𝓡∂ 2).symm z) ∈ (cChart x₂).source := hz.1.2
        have hz1' := hz1; rw [hT₁] at hz1'; rw [hS₂] at hz2
        exact ⟨⟨hz1'.1, by
          change ((S.atlas.chartAt (eC₁ x₁).val).symm ((𝓡∂ 2).symm z)) ∈ (S.atlas.chartAt (eC₁ x₂).val).source
          rw [← hI₁ _ hz1]; exact hz2.1⟩, hz.2⟩).congr fun z hz ↦ by
          have hz1 : (𝓡∂ 2).symm z ∈ (cChart x₁).target := by
            simpa only [OpenPartialHomeomorph.symm_symm] using hz.1.1
          have hz2 : (cChart x₁).symm ((𝓡∂ 2).symm z) ∈ (cChart x₂).source := hz.1.2
          change (cChart x₂ ((cChart x₁).symm ((𝓡∂ 2).symm z))).1 =
            ((S.atlas.chartAt (eC₁ x₂).val) ((S.atlas.chartAt (eC₁ x₁).val).symm ((𝓡∂ 2).symm z))).1
          rw [hF₂ _ hz2, hI₁ _ hz1]
  have hsmooth_incl : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Plane) ∞ (Subtype.val : ↥C₁ → X) := by
    intro y
    by_cases hy : (eC₁ y).val ∈ sph_S
    · obtain ⟨Ψ, _, hΨi, _, _, hT, _, hI⟩ := hcB y hy
      have hmy := hcMem y
      have hsub_val : (Subtype.val : ↥C₁ → X) =ᶠ[𝓝 y]
          (fun z : ↥C₁ ↦ (ch.symm ((𝓡∂ 2).symm (Ψ.symm (extChartAt (𝓡∂ 2) y z)))).val) := by
        filter_upwards [(cChart y).open_source.mem_nhds hmy] with z hz
        have ht := (cChart y).map_source hz; rw [hT] at ht
        have h := hI (cChart y z) ((cChart y).map_source hz)
        rw [(cChart y).left_inv hz] at h
        obtain ⟨hpos, _, _, _⟩ := hcl_prop _ (ball_subset_closedBall (hsub_2r ht.2))
        have hsymm_eq : (𝓡∂ 2).symm (Ψ.symm (cChart y z).1) = ⟨Ψ.symm (cChart y z).1, hpos.le⟩ :=
          Subtype.ext ((𝓡∂ 2).right_inv (by rw [range_half2]; exact hpos.le))
        have hval : z.val = (eInt.symm (Ψ.symm (cChart y z).1)).val := by
          have := congrArg (fun u : S.carrier ↦ u.val) h
          exact this
        rw [hval]
        have hval2 : (eInt.symm (Ψ.symm (cChart y z).1)).val =
            (ch.symm ((𝓡∂ 2).symm (Ψ.symm (cChart y z).1))).val := by
          rw [hsymm_eq]
          change (if h' : Ψ.symm (cChart y z).1 ∈ ball c (3 * r) then
              ch.symm ⟨Ψ.symm (cChart y z).1, (hcl_prop _ (ball_subset_closedBall h')).1.le⟩
            else ps).val = _
          rw [dite_eq_left (hsub_2r ht.2)]
        exact hval2
      have ht0 : extChartAt (𝓡∂ 2) y y ∈ Ψ.target := by
        have := (cChart y).map_source hmy; rw [hT] at this; exact this.1
      have hball0 : Ψ.symm (extChartAt (𝓡∂ 2) y y) ∈ ball c (2 * r) := by
        have := (cChart y).map_source hmy; rw [hT] at this; exact this.2
      obtain ⟨hpos0, _, hvtgt0, _⟩ := hcl_prop _ (ball_subset_closedBall (hsub_2r hball0))
      have hsymm0 : (𝓡∂ 2).symm (Ψ.symm (extChartAt (𝓡∂ 2) y y)) = ⟨Ψ.symm (extChartAt (𝓡∂ 2) y y), hpos0.le⟩ :=
        Subtype.ext ((𝓡∂ 2).right_inv (by rw [range_half2]; exact hpos0.le))
      have hch_s : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Plane) ∞ (fun w : EuclideanHalfSpace 2 ↦ (ch.symm w).val)
          ((𝓡∂ 2).symm (Ψ.symm (extChartAt (𝓡∂ 2) y y))) := by
        have h1 : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ ch.symm
            ((𝓡∂ 2).symm (Ψ.symm (extChartAt (𝓡∂ 2) y y))) :=
          (contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡∂ 2) (n := ∞)
            (IsManifold.chart_mem_maximalAtlas ps)).contMDiffAt
            (ch.open_target.mem_nhds (hsymm0.symm ▸ hvtgt0))
        exact (S.smooth_inclusion _).comp _ h1
      have hhalf_s : ContMDiffAt 𝓘(ℝ, E2) (𝓡∂ 2) ∞ (𝓡∂ 2).symm (Ψ.symm (extChartAt (𝓡∂ 2) y y)) := by
        rw [contMDiffAt_iff]
        have hev : ∀ᶠ z in 𝓝 (Ψ.symm (extChartAt (𝓡∂ 2) y y)), ((𝓡∂ 2).symm z).1 = z :=
          Filter.eventually_of_mem (isOpen_posHalf.mem_nhds hpos0) fun z hz ↦
            (𝓡∂ 2).right_inv (by rw [range_half2]; exact le_of_lt (show 0 < z 0 from hz))
        refine ⟨((⟨rfl⟩ : Topology.IsInducing (Subtype.val : EuclideanHalfSpace 2 → E2)).continuousAt_iff).mpr
          (continuousAt_id.congr (hev.mono fun _ h ↦ h.symm)),
          (contDiffWithinAt_id (s := range (𝓘(ℝ, E2)))).congr_of_eventuallyEq
            (nhdsWithin_le_nhds hev)
            ((𝓡∂ 2).right_inv (by rw [range_half2]; exact hpos0.le))⟩
      have hΨs : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ Ψ.symm (extChartAt (𝓡∂ 2) y y) :=
        (hΨi.contDiffAt (Ψ.open_target.mem_nhds ht0)).contMDiffAt
      have hcomp_s : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, Plane) ∞
          ((fun w : EuclideanHalfSpace 2 ↦ (ch.symm w).val) ∘ (𝓡∂ 2).symm ∘ Ψ.symm)
          (extChartAt (𝓡∂ 2) y y) :=
        ContMDiffAt.comp (I' := 𝓡∂ 2) (extChartAt (𝓡∂ 2) y y) hch_s
          (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (extChartAt (𝓡∂ 2) y y) hhalf_s hΨs)
      exact (hcomp_s.comp y contMDiffAt_extChartAt).congr_of_eventuallyEq hsub_val
    · obtain ⟨_, hT, _, hI⟩ := hcA y hy
      have hmy := hcMem y
      have ht0 : cChart y y ∈ (S.atlas.chartAt (eC₁ y).val).target := by
        have := (cChart y).map_source hmy; rw [hT] at this; exact this.1
      have hcs_s : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Plane) ∞
          (fun w : EuclideanHalfSpace 2 ↦ ((S.atlas.chartAt (eC₁ y).val).symm w).val)
          (cChart y y) :=
        (S.smooth_inclusion _).comp _
          ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡∂ 2) (n := ∞)
            (IsManifold.chart_mem_maximalAtlas (eC₁ y).val)).contMDiffAt
            ((S.atlas.chartAt (eC₁ y).val).open_target.mem_nhds ht0))
      have hch_at : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (cChart y) y :=
        (contMDiffOn_of_mem_maximalAtlas (I := 𝓡∂ 2) (n := ∞)
          (IsManifold.chart_mem_maximalAtlas y)).contMDiffAt
          ((cChart y).open_source.mem_nhds hmy)
      exact (hcs_s.comp y hch_at).congr_of_eventuallyEq (by
        filter_upwards [(cChart y).open_source.mem_nhds hmy] with z hz
        have h := hI (cChart y z) ((cChart y).map_source hz)
        rw [(cChart y).left_inv hz] at h
        exact congrArg Subtype.val h)
  -- Boundary characterization.
  have hbdry_iff : ∀ x : ↥C₁,
      x ∈ (𝓡∂ 2).boundary ↥C₁ ↔ (eC₁ x).val ∈ S.boundary ∨ (eC₁ x).val ∈ sph_S := by
    intro x
    rw [mem_boundary_half2_iff x]
    by_cases hx : (eC₁ x).val ∈ sph_S
    · obtain ⟨Ψ, _, _, hΨ_half, hS, _, hF, _⟩ := hcB x hx
      refine ⟨fun _ ↦ Or.inr hx, fun _ ↦ ?_⟩
      change (cChart x x).1 0 = 0
      rw [hF x (hcMem x)]
      have hnorm : ‖eInt (eC₁ x).val - c‖ = r := (heInt_sph _ (hsph_sub_W3r hx)).mp hx
      have hsrc : eInt (eC₁ x).val ∈ Ψ.source := by have := hcMem x; rw [hS] at this; exact this.2
      have hge : 0 ≤ (Ψ (eInt (eC₁ x).val)) 0 := (hΨ_half _ hsrc).mpr hnorm.symm.le
      refine le_antisymm ?_ hge
      by_contra hpos; push Not at hpos
      have hnhd : Ψ.source ∩ Ψ ⁻¹' {w : E2 | 0 < w 0} ∈ 𝓝 (eInt (eC₁ x).val) :=
        (Ψ.continuousOn.isOpen_inter_preimage Ψ.open_source isOpen_posHalf).mem_nhds ⟨hsrc, hpos⟩
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhd
      let v' : E2 := c + (1 - min (1 / 2) (ε / (2 * r))) • (eInt (eC₁ x).val - c)
      have hcoef_pos : 0 < min (1 / 2) (ε / (2 * r)) := lt_min (by norm_num) (by positivity)
      have hcoef_lt : min (1 / 2) (ε / (2 * r)) < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hv'_in : v' ∈ ball (eInt (eC₁ x).val) ε := by
        rw [mem_ball, dist_eq_norm, show v' - eInt (eC₁ x).val =
            -(min (1 / 2) (ε / (2 * r))) • (eInt (eC₁ x).val - c) by
          simp [v']; module,
          norm_smul, hnorm, Real.norm_eq_abs, abs_neg, abs_of_pos hcoef_pos]
        have : min (1 / 2) (ε / (2 * r)) ≤ ε / (2 * r) := min_le_right _ _
        have : min (1 / 2) (ε / (2 * r)) * r ≤ ε / 2 := by
          calc min (1 / 2) (ε / (2 * r)) * r ≤ (ε / (2 * r)) * r :=
                mul_le_mul_of_nonneg_right this hr.le
            _ = ε / 2 := by field_simp
        linarith
      have hv'_lt : ‖v' - c‖ < r := by
        rw [show v' - c = (1 - min (1 / 2) (ε / (2 * r))) • (eInt (eC₁ x).val - c) by simp [v'],
          norm_smul, hnorm, Real.norm_eq_abs, abs_of_pos (by linarith)]
        nlinarith
      have := (hΨ_half v' (hball hv'_in).1).mp (le_of_lt (hball hv'_in).2)
      linarith
    · obtain ⟨_, _, hF, _⟩ := hcA x hx
      have heq : (cChart x x).1 0 = (S.atlas.chartAt (eC₁ x).val (eC₁ x).val).1 0 :=
        congrArg (fun w : EuclideanHalfSpace 2 ↦ w.1 0) (hF x (hcMem x))
      change (cChart x x).1 0 = 0 ↔ _
      rw [heq, ← @mem_boundary_half2_iff S.carrier _ S.atlas (eC₁ x).val]
      exact ⟨Or.inl, fun h ↦ h.resolve_right hx⟩
  have hbdry_disj : ∀ x ∈ S.boundary, x ∉ sph_S := fun x hx hsp ↦
    (hW3r_int x (hsph_sub_W3r hsp)).2 (by rw [CompactSmoothSubsurface.ambientBoundary]; exact ⟨x, hx, rfl⟩)
  have hS_bdry_closed : IsClosed S.boundary := (S.isCompact_boundary (by decide)).isClosed
  -- Homeomorphism `eBdry : ↥((𝓡∂ 2).boundary ↥C₁) ≃ₜ ↥S.boundary ⊕ ↥(sphere c r)`.
  let toSum : ↥((𝓡∂ 2).boundary ↥C₁) → ↥S.boundary ⊕ ↥(sphere c r) := fun x ↦
    if hx : (eC₁ x.1).val ∈ S.boundary then Sum.inl ⟨(eC₁ x.1).val, hx⟩
    else Sum.inr ⟨eInt (eC₁ x.1).val, by
      have hsp := ((hbdry_iff x.1).mp x.2).resolve_left hx
      simpa [mem_sphere, dist_eq_norm] using (heInt_sph _ (hsph_sub_W3r hsp)).mp hsp⟩
  let invSum : ↥S.boundary ⊕ ↥(sphere c r) → ↥((𝓡∂ 2).boundary ↥C₁)
    | Sum.inl b =>
      ⟨eC₁.symm ⟨b.1, fun hB ↦ (hW3r_int b.1 (hB_S_sub_W3r hB)).2
          (by rw [CompactSmoothSubsurface.ambientBoundary]; exact ⟨b.1, b.2, rfl⟩)⟩,
        (hbdry_iff _).mpr (Or.inl (by simp [b.2]))⟩
    | Sum.inr v =>
      ⟨eC₁.symm ⟨eInt.symm v.1, by
        have hmem_v : eInt.symm v.1 ∈ W_3r :=
          eInt.map_target (hsub_clr (sphere_subset_closedBall v.2))
        have hnotB : eInt.symm v.1 ∉ B_S := by
          rw [heInt_not_B _ hmem_v, eInt.right_inv (hsub_clr (sphere_subset_closedBall v.2))]
          have hv : ‖v.1 - c‖ = r := by simpa [mem_sphere, dist_eq_norm] using v.2
          linarith
        exact hnotB⟩,
        (hbdry_iff _).mpr (Or.inr ⟨v.1, v.2, rfl⟩)⟩
  let eBdryEquiv : ↥S.boundary ⊕ ↥(sphere c r) ≃ ↥((𝓡∂ 2).boundary ↥C₁) :=
    { toFun := invSum
      invFun := toSum
      left_inv := fun s ↦ by
        cases s with
        | inl b => simp [toSum, invSum, b.2]
        | inr v =>
          have hnb : eInt.symm v.1 ∉ S.boundary := fun hb ↦
            hbdry_disj _ hb ⟨v.1, v.2, rfl⟩
          simp only [invSum, toSum, eC₁.apply_symm_apply, dite_eq_right hnb]
          congr 1; apply Subtype.ext
          exact eInt.right_inv (hsub_clr (sphere_subset_closedBall v.2))
      right_inv := fun x ↦ by
        apply Subtype.ext; apply eC₁.injective; apply Subtype.ext
        by_cases hx : (eC₁ x.1).val ∈ S.boundary
        · simp [toSum, invSum, hx]
        · have hsp := ((hbdry_iff x.1).mp x.2).resolve_left hx
          simp only [toSum, dite_eq_right hx, invSum, eC₁.apply_symm_apply]
          exact eInt.left_inv (hsph_sub_W3r hsp) }
  have hinvSum_cont : Continuous invSum := by
    refine continuous_sum_dom.mpr ⟨?_, ?_⟩
    · exact Continuous.subtype_mk
        (eC₁.symm.continuous.comp (continuous_subtype_val.subtype_mk _)) _
    · refine Continuous.subtype_mk (eC₁.symm.continuous.comp (Continuous.subtype_mk ?_ _)) _
      exact (eInt.continuousOn_symm.mono
        (sphere_subset_closedBall.trans hsub_clr)).comp_continuous continuous_subtype_val
        (fun v ↦ v.2)
  have _ : CompactSpace (↥S.boundary ⊕ ↥(sphere c r)) := by
    have _ : CompactSpace ↥S.boundary := isCompact_iff_compactSpace.mp (S.isCompact_boundary (by decide))
    have _ : CompactSpace ↥(sphere c r) := isCompact_iff_compactSpace.mp (isCompact_sphere c r)
    infer_instance
  let eBdry : ↥((𝓡∂ 2).boundary ↥C₁) ≃ₜ ↥S.boundary ⊕ ↥(sphere c r) :=
    (Continuous.homeoOfEquivCompactToT2 (f := eBdryEquiv) hinvSum_cont).symm
  have hLC_bdry : LocallyConnectedSpace ((𝓡∂ 2).boundary ↥C₁) := by
    let _ : LocallyConnectedSpace ↥S.boundary := S.locallyConnected_boundary
    let _ : LocallyConnectedSpace ↥(sphere c r) := by
      let heS : ↥(sphere c r) ≃ₜ ↥(sphere (0 : E2) 1) :=
        { toFun := fun v ↦ ⟨r⁻¹ • (v.1 - c), by
            have hv : ‖v.1 - c‖ = r := by simpa [mem_sphere, dist_eq_norm] using v.2
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hr), hv, inv_mul_cancel₀ hr.ne']⟩
          invFun := fun u ↦ ⟨c + r • u.1, by
            have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
            rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
              Real.norm_eq_abs, abs_of_pos hr]⟩
          left_inv := fun v ↦ Subtype.ext (by simp [smul_smul, mul_inv_cancel₀ hr.ne'])
          right_inv := fun u ↦ Subtype.ext (by simp [smul_smul, inv_mul_cancel₀ hr.ne'])
          continuous_toFun :=
            ((continuous_const (y := r⁻¹)).smul
              (continuous_subtype_val.sub (continuous_const (y := c)))).subtype_mk
              (fun v ↦ by
                have hv : ‖v.1 - c‖ = r := by simpa [mem_sphere, dist_eq_norm] using v.2
                change r⁻¹ • (v.1 - c) ∈ sphere (0 : E2) 1
                rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
                  abs_of_pos (inv_pos.mpr hr), hv, inv_mul_cancel₀ hr.ne'])
          continuous_invFun :=
            ((continuous_const (y := c)).add
              ((continuous_const (y := r)).smul continuous_subtype_val)).subtype_mk
              (fun u ↦ by
                have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
                change c + r • u.1 ∈ sphere c r
                rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
                  Real.norm_eq_abs, abs_of_pos hr]) }
      let _ : LocallyConnectedSpace ↥(sphere (0 : E2) 1) :=
        ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
      exact heS.locallyConnectedSpace
    let _ : LocallyConnectedSpace (↥S.boundary ⊕ ↥(sphere c r)) := by
      refine locallyConnectedSpace_iff_connected_subsets.mpr fun s U hU ↦ ?_
      cases s
      · next a =>
        have ha : Sum.inl ⁻¹' U ∈ 𝓝 a := continuous_inl.continuousAt.preimage_mem_nhds hU
        obtain ⟨V, hV_nhd, hV_conn, hV_sub⟩ :=
          (locallyConnectedSpace_iff_connected_subsets.mp S.locallyConnected_boundary) a _ ha
        refine ⟨Sum.inl '' V, ?_, hV_conn.image Sum.inl continuous_inl.continuousOn,
          image_subset_iff.mpr hV_sub⟩
        have hO : IsOpen ((Sum.inl : ↥S.boundary → ↥S.boundary ⊕ ↥(sphere c r)) '' interior V) :=
          isOpen_sum_iff.mpr ⟨by rw [Set.preimage_image_eq _ Sum.inl_injective]; exact isOpen_interior, by simp⟩
        exact Filter.mem_of_superset (hO.mem_nhds ⟨a, mem_interior_iff_mem_nhds.mpr hV_nhd, rfl⟩)
          (image_mono interior_subset)
      · next b =>
        have hb : Sum.inr ⁻¹' U ∈ 𝓝 b := continuous_inr.continuousAt.preimage_mem_nhds hU
        obtain ⟨V, hV_nhd, hV_conn, hV_sub⟩ :=
          (locallyConnectedSpace_iff_connected_subsets.mp inferInstance) b _ hb
        refine ⟨Sum.inr '' V, ?_, hV_conn.image Sum.inr continuous_inr.continuousOn,
          image_subset_iff.mpr hV_sub⟩
        have hO : IsOpen ((Sum.inr : ↥(sphere c r) → ↥S.boundary ⊕ ↥(sphere c r)) '' interior V) :=
          isOpen_sum_iff.mpr ⟨by simp, by rw [Set.preimage_image_eq _ Sum.inr_injective]; exact isOpen_interior⟩
        exact Filter.mem_of_superset (hO.mem_nhds ⟨b, mem_interior_iff_mem_nhds.mpr hV_nhd, rfl⟩)
          (image_mono interior_subset)
    exact eBdry.locallyConnectedSpace
  let S₁ : CompactSmoothSubsurface X ∞ :=
    { carrier := C₁
      isCompact_carrier := hC₁_comp
      atlas := A₁
      isManifold_carrier := hM₁
      smooth_inclusion := hsmooth_incl
      locallyConnected_boundary := hLC_bdry }
  -- Verify `S₁.carrier ⊆ S.carrier \ {p}`, `avoid` preservation, and `twiceEulerDefect`.
  refine ⟨S₁, ?_, ?_, ?_⟩
  · intro y hy
    refine ⟨hy.1, fun hyeq ↦ hy.2 ⟨ps, ⟨c, mem_ball_self hr, eInt.left_inv heInt_ps⟩, hyeq.symm⟩⟩
  · intro q hq_av hq_int
    have hq_not_BX : q ∉ B_X := by
      rintro ⟨x, ⟨v, hv, rfl⟩, hxq⟩
      obtain ⟨_, _, _, hna⟩ := hcl_prop v (ball_subset_closedBall (hsub_r hv))
      have hveq : (ch.symm ⟨v, (hcl_prop v (ball_subset_closedBall (hsub_r hv))).1.le⟩).val = q := by
        rw [← hxq]; change (ch.symm ⟨v, _⟩).val = (if h : v ∈ ball c (3 * r) then ch.symm ⟨v, _⟩ else ps).val
        rw [dite_eq_left (hsub_r hv)]
      exact hna (hveq.symm ▸ hq_av)
    refine ⟨⟨hq_int.1, hq_not_BX⟩, fun hbdry ↦ ?_⟩
    obtain ⟨q₁, hq₁, hq₁e⟩ : ∃ q₁ ∈ S₁.boundary, q₁.val = q := by
      simpa [CompactSmoothSubsurface.ambientBoundary] using hbdry
    have hq₁_eq : (eC₁ q₁).val = ⟨q, hq_int.1⟩ := Subtype.ext hq₁e
    rcases (hbdry_iff q₁).mp hq₁ with hb | hsp
    · exact hq_int.2 (by rw [CompactSmoothSubsurface.ambientBoundary]; exact ⟨⟨q, hq_int.1⟩, hq₁_eq ▸ hb, rfl⟩)
    · obtain ⟨v, hv, hve⟩ := hsp
      obtain ⟨_, _, _, hna⟩ := hcl_prop v (closedBall_subset_closedBall (by linarith) (sphere_subset_closedBall hv))
      have hv_eq : (ch.symm ⟨v, (hcl_prop v (closedBall_subset_closedBall (by linarith) (sphere_subset_closedBall hv))).1.le⟩).val = q := by
        have : (eInt.symm v).val = q := by rw [hve, hq₁_eq]
        rw [← this]; change _ = (if h : v ∈ ball c (3 * r) then ch.symm ⟨v, _⟩ else ps).val
        rw [dite_eq_left (hsub_clr (sphere_subset_closedBall hv))]
      exact hna (hv_eq.symm ▸ hq_av)
  · symm
    refine twiceEulerDefect_eq_of_excised_components_and_euler S S₁ ?_ ?_ ?_
    · -- `b₀' = b₀`
      rw [Nat.card_congr (connectedComponentsEquivOfHomeomorph eC₁)]
      have hB_sub_W2r : B_S ⊆ W_2r := fun _ ⟨v, hv, hve⟩ ↦ ⟨v, ball_subset_ball (by linarith) hv, hve⟩
      refine connectedComponents_sdiff_card_eq hB_S_open hB_sub_W2r
        (((convex_ball c (2 * r)).isConnected (nonempty_ball.mpr (by positivity))).image _
          (eInt.continuousOn_symm.mono hsub_2r))
        (by
          have hA_eq : W_2r \ B_S = eInt.symm '' (ball c (2 * r) \ ball c r) := by
            ext x; constructor
            · rintro ⟨⟨v, hv, rfl⟩, hxB⟩
              refine ⟨v, ⟨hv, fun hvr ↦ hxB ⟨v, hvr, rfl⟩⟩, rfl⟩
            · rintro ⟨v, ⟨hv, hvr⟩, rfl⟩
              refine ⟨⟨v, hv, rfl⟩, fun ⟨w, hw, hwe⟩ ↦ hvr ?_⟩
              have := eInt.symm.injOn (hsub_r hw) (hsub_2r hv) hwe
              rwa [← this]
          rw [hA_eq]
          have hconn_ann : _root_.IsConnected (ball c (2 * r) \ ball c r) := by
            have hrank_e2 : 1 < Module.rank ℝ E2 := by
              rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
            have hconn_prod : _root_.IsConnected (sphere (0 : E2) 1 ×ˢ Ico r (2 * r)) :=
              (isConnected_sphere hrank_e2 (0 : E2) zero_le_one).prod
                (isConnected_Ico (by linarith))
            have himg : (fun p : E2 × ℝ ↦ c + p.2 • p.1) '' (sphere (0 : E2) 1 ×ˢ Ico r (2 * r)) =
                ball c (2 * r) \ ball c r := by
              ext v; constructor
              · rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
                have hun : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
                have hsn : ‖s • u‖ = s := by
                  rw [norm_smul, hun, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith [hs.1])]
                exact ⟨by simpa [mem_ball, dist_eq_norm, add_sub_cancel_left, hsn] using hs.2,
                  by simpa [mem_ball, dist_eq_norm, add_sub_cancel_left, hsn, not_lt] using hs.1⟩
              · rintro ⟨hlt, hge⟩
                have hge' : r ≤ ‖v - c‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hge
                have hlt' : ‖v - c‖ < 2 * r := by simpa [mem_ball, dist_eq_norm] using hlt
                refine ⟨(‖v - c‖⁻¹ • (v - c), ‖v - c‖), ⟨?_, hge', hlt'⟩, ?_⟩
                · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
                    abs_of_pos (inv_pos.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
                · simp [smul_smul, mul_inv_cancel₀ (by linarith : ‖v - c‖ ≠ 0)]
            rw [← himg]
            exact hconn_prod.image _ (continuous_const.add (continuous_snd.smul continuous_fst)).continuousOn
          exact hconn_ann.image _ (eInt.continuousOn_symm.mono (Set.sdiff_subset.trans hsub_2r)))
        (fun x hx ↦ by
          have : closure B_S ⊆ clB_S := closure_minimal
            (fun _ ⟨v, hv, hve⟩ ↦ ⟨v, ball_subset_closedBall hv, hve⟩) hclB_S_closed
          obtain ⟨v, hv, hve⟩ := this hx
          by_cases hlt : ‖v - c‖ < r
          · exact Or.inl ⟨v, by simpa [mem_ball, dist_eq_norm] using hlt, hve⟩
          · refine Or.inr ⟨⟨v, by
              have hle : ‖v - c‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hv
              simpa [mem_ball, dist_eq_norm] using (by linarith : ‖v - c‖ < 2 * r), hve⟩,
              fun ⟨w, hw, hwe⟩ ↦ by
                have hwv : w = v := eInt.symm.injOn (hsub_r hw) (hsub_clr hv) (hwe.trans hve.symm)
                rw [hwv] at hw
                exact hlt (by simpa [mem_ball, dist_eq_norm] using hw)⟩)
    · -- `k_bdry' = k_bdry + 1`
      have hrank_e2 : 1 < Module.rank ℝ E2 := by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
      have hconn_sph : ConnectedSpace ↥(sphere c r) :=
        isConnected_iff_connectedSpace.mp
          (isConnected_sphere hrank_e2 c hr.le)
      have hcard_sph : Nat.card (ConnectedComponents ↥(sphere c r)) = 1 := by
        have _ : Subsingleton (ConnectedComponents ↥(sphere c r)) := inferInstance
        have _ : Nonempty (ConnectedComponents ↥(sphere c r)) :=
          ⟨ConnectedComponents.mk ⟨c + r • WithLp.toLp 2 ![1, 0], by
            rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_pos hr, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp⟩⟩
        exact Nat.card_unique
      have _ : Finite (ConnectedComponents ↥S.boundary) :=
        S.finite_boundaryComponents (by simp)
      have _ : Finite (ConnectedComponents ↥(sphere c r)) := Nat.finite_of_card_ne_zero (by rw [hcard_sph]; norm_num)
      change Nat.card (ConnectedComponents ↥((𝓡∂ 2).boundary ↥C₁)) =
        Nat.card (ConnectedComponents ↥S.boundary) + 1
      rw [Nat.card_congr (connectedComponentsEquivOfHomeomorph eBdry),
        card_connectedComponents_sum, hcard_sph]
    · -- `χ' = χ - 1`
      let U : Set S.carrier := (eInt.symm '' closedBall c (r / 2))ᶜ
      let V : Set S.carrier := W_2r
      have hU_open : IsOpen U := hclHr_closed.isOpen_compl
      have hV_open : IsOpen V := hW2r_open
      have hUV : U ∪ V = univ := by
        ext x; simp only [mem_union, mem_univ, iff_true]
        by_cases hx : x ∈ eInt.symm '' closedBall c (r / 2)
        · obtain ⟨v, hv, rfl⟩ := hx
          exact Or.inr ⟨v, closedBall_subset_ball (by linarith) hv, rfl⟩
        · exact Or.inl hx
      have hV_equiv : ContinuousMap.HomotopyEquiv V (PUnit.{v + 1}) := by
        let heV : V ≃ₜ ↥(ball c (2 * r)) :=
          { toFun := fun x ↦ ⟨eInt x.1, by
              obtain ⟨v, hv, hve⟩ := x.2
              rw [← hve, eInt.right_inv (hsub_2r hv)]; exact hv⟩
            invFun := fun v ↦ ⟨eInt.symm v.1, v.1, v.2, rfl⟩
            left_inv := fun x ↦ Subtype.ext (eInt.left_inv (hW2r_sub_W3r x.2))
            right_inv := fun v ↦ Subtype.ext (eInt.right_inv (hsub_2r v.2))
            continuous_toFun :=
              ((eInt.continuousOn.mono hW2r_sub_W3r).comp_continuous continuous_subtype_val
                (fun x ↦ x.2)).subtype_mk
                (fun x ↦ by
                  obtain ⟨v, hv, hve⟩ := x.2
                  change eInt x.1 ∈ ball c (2 * r)
                  rw [← hve, eInt.right_inv (hsub_2r hv)]
                  exact hv)
            continuous_invFun :=
              ((eInt.continuousOn_symm.mono hsub_2r).comp_continuous continuous_subtype_val
                (fun v ↦ v.2)).subtype_mk (fun v ↦ ⟨v.1, v.2, rfl⟩) }
        let _ : ContractibleSpace ↥(ball c (2 * r)) :=
          (convex_ball c (2 * r)).contractibleSpace ⟨c, mem_ball_self (by positivity)⟩
        exact heV.toHomotopyEquiv.trans homotopyEquivPUnitOfContractible
      have hI_equiv : ContinuousMap.HomotopyEquiv ↥(U ∩ V) ↥(sphere (0 : E2u.{v}) 1) := by
        let heI : ↥(U ∩ V) ≃ₜ ↥(ball c (2 * r) \ closedBall c (r / 2)) :=
          { toFun := fun x ↦ ⟨eInt x.1, by
              obtain ⟨v, hv, hve⟩ := x.2.2
              have hv_eq : eInt x.1 = v := by rw [← hve, eInt.right_inv (hsub_2r hv)]
              rw [hv_eq]
              exact ⟨hv, fun hcl ↦ x.2.1 ⟨v, hcl, hve⟩⟩⟩
            invFun := fun v ↦ ⟨eInt.symm v.1,
              fun ⟨w, hw, hwe⟩ ↦ v.2.2 (by
                have := eInt.symm.injOn (hsub_h2r hw) (hsub_2r v.2.1) hwe
                rwa [← this]),
              ⟨v.1, v.2.1, rfl⟩⟩
            left_inv := fun x ↦ Subtype.ext (eInt.left_inv (hW2r_sub_W3r x.2.2))
            right_inv := fun v ↦ Subtype.ext (eInt.right_inv (hsub_2r v.2.1))
            continuous_toFun :=
              ((eInt.continuousOn.mono hW2r_sub_W3r).comp_continuous continuous_subtype_val
                (fun x ↦ x.2.2)).subtype_mk
                (fun x ↦ by
                  obtain ⟨v, hv, hve⟩ := x.2.2
                  have hv_eq : eInt x.1 = v := by rw [← hve, eInt.right_inv (hsub_2r hv)]
                  change eInt x.1 ∈ ball c (2 * r) \ closedBall c (r / 2)
                  rw [hv_eq]
                  exact ⟨hv, fun hcl ↦ x.2.1 ⟨v, hcl, hve⟩⟩)
            continuous_invFun :=
              ((eInt.continuousOn_symm.mono (Set.sdiff_subset.trans hsub_2r)).comp_continuous
                continuous_subtype_val (fun v ↦ v.2)).subtype_mk
                (fun v ↦ ⟨fun ⟨w, hw, hwe⟩ ↦ v.2.2 (by
                  have := eInt.symm.injOn (hsub_h2r hw) (hsub_2r v.2.1) hwe
                  rwa [← this]), ⟨v.1, v.2.1, rfl⟩⟩) }
        exact heI.toHomotopyEquiv.trans (annulusHomotopyEquivSphere.{v} c hr)
      -- Radial push `U → ↥(B_Sᶜ)` mapping `s ∈ (r/2, r]` to `r` and fixing `s ≥ r`.
      let pushE (t : ℝ) (v : E2) : E2 :=
        let s : ℝ := ‖v - c‖
        c + (((1 - t) * s + t * max r s) / s) • (v - c)
      let pushF (t : ℝ) (x : U) : S.carrier :=
        if x.1 ∈ W_2r then eInt.symm (pushE t (eInt x.1)) else x.1
      have hpushE_norm : ∀ (t : ℝ) (v : E2), 0 ≤ t → t ≤ 1 → r / 2 < ‖v - c‖ →
          ‖pushE t v - c‖ = (1 - t) * ‖v - c‖ + t * max r ‖v - c‖ := fun t v ht0 ht1 hgt ↦ by
        have hs_pos : 0 < ‖v - c‖ := by linarith
        have hnum_pos : 0 < (1 - t) * ‖v - c‖ + t * max r ‖v - c‖ := by
          have : ‖v - c‖ ≤ max r ‖v - c‖ := le_max_right _ _
          nlinarith
        change ‖c + (((1 - t) * ‖v - c‖ + t * max r ‖v - c‖) / ‖v - c‖) • (v - c) - c‖ = _
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hnum_pos hs_pos), div_mul_cancel₀ _ hs_pos.ne']
      have hpushE_mem : ∀ (t : ℝ) (v : E2), 0 ≤ t → t ≤ 1 →
          v ∈ ball c (2 * r) \ closedBall c (r / 2) →
          pushE t v ∈ ball c (2 * r) \ closedBall c (r / 2) := fun t v ht0 ht1 hv ↦ by
        have hgt : r / 2 < ‖v - c‖ := by simpa [mem_closedBall, dist_eq_norm, not_le] using hv.2
        have hlt : ‖v - c‖ < 2 * r := by simpa [mem_ball, dist_eq_norm] using hv.1
        have hnm := hpushE_norm t v ht0 ht1 hgt
        refine ⟨?_, ?_⟩
        · rw [mem_ball, dist_eq_norm, hnm]
          have : max r ‖v - c‖ < 2 * r := max_lt (by linarith) hlt
          have h1 : (1 - t) * ‖v - c‖ ≤ (1 - t) * (2 * r) :=
            mul_le_mul_of_nonneg_left hlt.le (by linarith)
          have h2 : t * max r ‖v - c‖ ≤ t * (2 * r) :=
            mul_le_mul_of_nonneg_left this.le ht0
          nlinarith
        · rw [mem_closedBall, dist_eq_norm, hnm, not_le]
          have : ‖v - c‖ ≤ max r ‖v - c‖ := le_max_right _ _
          nlinarith
      have hpushE_id : ∀ (t : ℝ) (v : E2), r ≤ ‖v - c‖ → pushE t v = v := fun t v hge ↦ by
        have hs_pos : 0 < ‖v - c‖ := by linarith
        change c + (((1 - t) * ‖v - c‖ + t * max r ‖v - c‖) / ‖v - c‖) • (v - c) = v
        rw [max_eq_right hge, show (1 - t) * ‖v - c‖ + t * ‖v - c‖ = ‖v - c‖ by ring,
          div_self hs_pos.ne', one_smul, add_sub_cancel]
      have hpushF_cont : Continuous (fun p : unitInterval × U ↦ pushF p.1.1 p.2) := by
        let K₁ : Set (unitInterval × U) :=
          (fun p ↦ p.2.1) ⁻¹' (eInt.symm '' closedBall c (3 * r / 2))
        let K₂ : Set (unitInterval × U) :=
          (fun p ↦ p.2.1) ⁻¹' B_Sᶜ
        have hK₁_cl : IsClosed K₁ :=
          ((isCompact_closedBall c (3 * r / 2)).image_of_continuousOn
            (eInt.continuousOn_symm.mono (closedBall_subset_ball (by linarith)))).isClosed.preimage
            (continuous_subtype_val.comp continuous_snd)
        have hK₂_cl : IsClosed K₂ := hB_S_open.isClosed_compl.preimage
          (continuous_subtype_val.comp continuous_snd)
        have hcov : K₁ ∪ K₂ = univ := by
          ext ⟨t, x⟩; simp only [mem_union, mem_univ, iff_true]
          by_cases hx : x.1 ∈ B_S
          · obtain ⟨v, hv, hve⟩ := hx
            exact Or.inl ⟨v, ball_subset_closedBall (ball_subset_ball (by linarith) hv), hve⟩
          · exact Or.inr hx
        have hK₁_cont : ContinuousOn (fun p : unitInterval × U ↦ pushF p.1.1 p.2) K₁ := by
          refine ContinuousOn.congr (f := fun p : unitInterval × U ↦ eInt.symm (pushE p.1.1 (eInt p.2.1))) ?_ ?_
          · have heq_sub : ∀ p ∈ K₁, p.2.1 ∈ W_2r := fun p ⟨v, hv, hve⟩ ↦
              ⟨v, closedBall_subset_ball (by linarith) hv, hve⟩
            have h1 : ContinuousOn (fun p : unitInterval × U ↦ eInt p.2.1) K₁ :=
              (eInt.continuousOn.mono fun _ h ↦ h).comp
                (continuous_subtype_val.comp continuous_snd).continuousOn
                (fun p hp ↦ hW2r_sub_W3r (heq_sub p hp))
            have hne : ∀ p ∈ K₁, ‖eInt p.2.1 - c‖ ≠ 0 := fun p ⟨v, hv, hve⟩ ↦ by
              have hveq : eInt p.2.1 = v :=
                (congrArg eInt hve.symm).trans (eInt.right_inv (closedBall_subset_ball (by linarith) hv))
              rw [hveq]
              have : r / 2 < ‖v - c‖ := by
                by_contra hle; push Not at hle
                exact p.2.2 ⟨v, by simpa [mem_closedBall, dist_eq_norm] using hle, hve⟩
              linarith
            have h2 : ContinuousOn (fun p : unitInterval × U ↦ pushE p.1.1 (eInt p.2.1)) K₁ := by
              have ht : ContinuousOn (fun p : unitInterval × U ↦ (p.1 : ℝ)) K₁ :=
                (continuous_subtype_val.comp continuous_fst).continuousOn
              have hv : ContinuousOn (fun p : unitInterval × U ↦ eInt p.2.1 - c) K₁ :=
                h1.sub continuousOn_const
              have hs : ContinuousOn (fun p : unitInterval × U ↦ ‖eInt p.2.1 - c‖) K₁ :=
                continuous_norm.comp_continuousOn hv
              exact continuousOn_const.add
                ((((continuousOn_const.sub ht).mul hs).add
                  (ht.mul (continuous_max.comp_continuousOn (continuousOn_const.prodMk hs)))).div
                  hs hne |>.smul hv)
            exact eInt.continuousOn_symm.comp h2 fun p ⟨v, hv, hve⟩ ↦ by
              have hveq : eInt p.2.1 = v :=
                (congrArg eInt hve.symm).trans (eInt.right_inv (closedBall_subset_ball (by linarith) hv))
              have hmem_a : v ∈ ball c (2 * r) \ closedBall c (r / 2) :=
                ⟨closedBall_subset_ball (by linarith) hv, fun hcl ↦ p.2.2 ⟨v, hcl, hve⟩⟩
              rw [hveq]
              exact hsub_2r (hpushE_mem p.1.1 v p.1.2.1 p.1.2.2 hmem_a).1
          · intro p hp
            have hW : p.2.1 ∈ W_2r := by
              obtain ⟨v, hv, hve⟩ := hp; exact ⟨v, closedBall_subset_ball (by linarith) hv, hve⟩
            simp [pushF, hW]
        have hK₂_cont : ContinuousOn (fun p : unitInterval × U ↦ pushF p.1.1 p.2) K₂ := by
          refine (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun p hp ↦ ?_
          change (if p.2.1 ∈ W_2r then eInt.symm (pushE p.1.1 (eInt p.2.1)) else p.2.1) = p.2.1
          by_cases hW : p.2.1 ∈ W_2r
          · simp only [ite_eq_left hW]
            rw [hpushE_id p.1.1 (eInt p.2.1) ((heInt_not_B _ (hW2r_sub_W3r hW)).mp hp),
              eInt.left_inv (hW2r_sub_W3r hW)]
          · simp [hW]
        exact continuousOn_univ.mp (hcov ▸ hK₁_cont.union_of_isClosed hK₂_cont hK₁_cl hK₂_cl)
      have hpushF_inU : ∀ (t : unitInterval) (x : U), pushF t.1 x ∈ U := fun t x ↦ by
        by_cases hW : x.1 ∈ W_2r
        · simp only [pushF, ite_eq_left hW]
          obtain ⟨v, hv, hve⟩ := hW
          have hveq : eInt x.1 = v := (congrArg eInt hve.symm).trans (eInt.right_inv (hsub_2r hv))
          have hmem_a : v ∈ ball c (2 * r) \ closedBall c (r / 2) :=
            ⟨hv, fun hcl ↦ x.2 ⟨v, hcl, hve⟩⟩
          have hp := hpushE_mem t.1 v t.2.1 t.2.2 hmem_a
          rw [hveq]; intro ⟨w, hw, hwe⟩
          exact hp.2 (by rwa [← eInt.symm.injOn (hsub_h2r hw) (hsub_2r hp.1) hwe])
        · simp [pushF, hW, x.2]
      have hpushF_one_notB : ∀ (x : U), pushF 1 x ∈ B_Sᶜ := fun x ↦ by
        by_cases hW : x.1 ∈ W_2r
        · simp only [pushF, ite_eq_left hW]
          obtain ⟨v, hv, hve⟩ := hW
          have hveq : eInt x.1 = v := (congrArg eInt hve.symm).trans (eInt.right_inv (hsub_2r hv))
          have hgt : r / 2 < ‖v - c‖ := by
            by_contra hle; push Not at hle
            exact x.2 ⟨v, by simpa [mem_closedBall, dist_eq_norm] using hle, hve⟩
          have hmem_a : v ∈ ball c (2 * r) \ closedBall c (r / 2) :=
            ⟨hv, fun hcl ↦ x.2 ⟨v, hcl, hve⟩⟩
          have hpt : pushE 1 v ∈ ball c (2 * r) := (hpushE_mem 1 v zero_le_one le_rfl hmem_a).1
          rw [hveq]
          have hmem_t : eInt.symm (pushE 1 v) ∈ W_3r := eInt.map_target (hsub_2r hpt)
          change eInt.symm (pushE 1 v) ∉ B_S
          rw [heInt_not_B _ hmem_t, eInt.right_inv (hsub_2r hpt),
            hpushE_norm 1 v zero_le_one le_rfl hgt]
          simp
        · simp only [pushF, ite_eq_right hW]
          exact fun hB ↦ hW (by obtain ⟨v, hv, hve⟩ := hB; exact ⟨v, ball_subset_ball (by linarith) hv, hve⟩)
      have hpush1_cont : Continuous (fun x : U ↦ pushF 1 x) :=
        hpushF_cont.comp (continuous_const (y := (1 : unitInterval)).prodMk continuous_id)
      have hto_cont : Continuous (fun x : U ↦ (⟨pushF 1 x, hpushF_one_notB x⟩ : ↥(B_Sᶜ))) :=
        hpush1_cont.subtype_mk hpushF_one_notB
      have hU_equiv_BC : ContinuousMap.HomotopyEquiv U ↥(B_Sᶜ : Set S.carrier) :=
        { toFun := ⟨fun x ↦ ⟨pushF 1 x, hpushF_one_notB x⟩, hto_cont⟩
          invFun := ⟨fun y ↦ ⟨y.1, fun ⟨v, hv, hve⟩ ↦ y.2 ⟨v, closedBall_subset_ball (by linarith) hv, hve⟩⟩,
            continuous_subtype_val.subtype_mk _⟩
          left_inv := ⟨{
            toFun := fun p ↦ ⟨pushF (unitInterval.symm p.1).1 p.2, hpushF_inU (unitInterval.symm p.1) p.2⟩
            continuous_toFun :=
              (hpushF_cont.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
            map_zero_left := fun x ↦ Subtype.ext (by simp [unitInterval.symm_zero])
            map_one_left := fun x ↦ Subtype.ext (by
              simp only [unitInterval.symm_one]
              change pushF 0 x = x.1
              by_cases hW : x.1 ∈ W_2r
              · simp only [pushF, ite_eq_left hW]
                have hs : 0 < ‖eInt x.1 - c‖ := by
                  obtain ⟨v, hv, hve⟩ := hW
                  have hveq : eInt x.1 = v := (congrArg eInt hve.symm).trans (eInt.right_inv (hsub_2r hv))
                  rw [hveq]
                  by_contra hle; push Not at hle
                  exact x.2 ⟨v, by simpa [mem_closedBall, dist_eq_norm] using (by linarith : ‖v - c‖ ≤ r / 2), hve⟩
                have : pushE 0 (eInt x.1) = eInt x.1 := by
                  change c + (((1 - (0 : ℝ)) * ‖eInt x.1 - c‖ + (0 : ℝ) * max r ‖eInt x.1 - c‖) / ‖eInt x.1 - c‖) • (eInt x.1 - c) = eInt x.1
                  simp [div_self hs.ne']
                rw [this, eInt.left_inv (hW2r_sub_W3r hW)]
              · simp [pushF, hW]) }⟩
          right_inv := ⟨{
            toFun := fun p ↦ p.2
            continuous_toFun := continuous_snd
            map_zero_left := fun y ↦ Subtype.ext (by
              symm
              change pushF 1 ⟨y.1, _⟩ = y.1
              by_cases hW : y.1 ∈ W_2r
              · simp only [pushF, ite_eq_left hW]
                rw [hpushE_id 1 (eInt y.1) ((heInt_not_B _ (hW2r_sub_W3r hW)).mp y.2),
                  eInt.left_inv (hW2r_sub_W3r hW)]
              · simp [pushF, hW])
            map_one_left := fun _ ↦ rfl }⟩ }
      exact eulerChar_eq_sub_one_of_annulus_cover hU_open hV_open hUV
        (hU_equiv_BC.trans eC₁.symm.toHomotopyEquiv) hV_equiv hI_equiv
        (fun n ↦ (finite_and_subsingleton_singularHomology_of_compactSmoothSubsurface S n).1)
        (fun n ↦ (finite_and_subsingleton_singularHomology_of_compactSmoothSubsurface S₁ n).1)
        (fun n hn ↦ (finite_and_subsingleton_singularHomology_of_compactSmoothSubsurface S n).2 hn)
        (fun n hn ↦ (finite_and_subsingleton_singularHomology_of_compactSmoothSubsurface S₁ n).2 hn)

/-- **100% unconditional puncture-removal genus bound** (Ilmanen 1995, Theorem 1, Step 4). -/
public theorem materialTwiceCappedGenus_punctureFilling_le.{v}
    {Y ι : Type v} [TopologicalSpace Y] [T2Space Y] [Nonempty Y] [ChartedSpace ℂ Y]
    [IsManifold IC ∞ Y]
    {φ : ι → 𝔻* → Y} (hφ_emb : ∀ i, IsOpenEmbedding (φ i))
    (hφ_atlas : ∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
      IsManifold.maximalAtlas IC ∞ Y)
    [T2Space (PunctureFilling φ)]
    {G : ℕ}
    (hY_genus :
      letI : ChartedSpace Plane Y := chartedSpacePlaneOfComplex Y
      materialTwiceCappedGenus ∞ (univ : Set Y) ≤ (G : ℕ∞)) :
    letI : ChartedSpace Plane (PunctureFilling φ) :=
      @chartedSpacePlaneOfComplex (PunctureFilling φ) _ (PunctureFilling.chartedSpace hφ_emb)
    materialTwiceCappedGenus ∞ (univ : Set (PunctureFilling φ)) ≤ (G : ℕ∞) := by
  let _ : ChartedSpace ℂ (PunctureFilling φ) := PunctureFilling.chartedSpace hφ_emb
  let _ : ChartedSpace Plane (PunctureFilling φ) := chartedSpacePlaneOfComplex (PunctureFilling φ)
  let _ : IsManifold 𝓘(ℝ, Plane) ∞ (PunctureFilling φ) :=
    isManifold_punctureFilling_plane hφ_emb hφ_atlas
  exact materialTwiceCappedGenus_punctureFilling_le_of_interior_step
    hφ_emb hφ_atlas hY_genus exists_subsurface_excising_interior_point

end LeanGeometry.Ilmanen1995
