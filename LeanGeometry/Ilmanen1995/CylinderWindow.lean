module

public import LeanGeometry.Ilmanen1995.MarkedOpenDisks
public import LeanGeometry.Ilmanen1995.CylinderCap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # One material and spatial disk on each selected cylinder -/

namespace LeanGeometry.Ilmanen1995.ShrinkingCylinder

open Filter Function MeasureTheory Metric Set Topology ProperImmersedSurfaceSlice
open scoped ContDiff ENNReal Manifold

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "coeff" => ((3 + 8192 * 4) * 67108864 : ℝ)

variable {X : Type*} [TopologicalSpace X]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {Λ : Measure E} {p : M} {θ : E → ℝ} {Q : Set E} {f : X → E}
    {A : EmbeddedShrinkerChartAtlas E} {ρ : ℝ → Measure M}
    {k t : ℕ → ℝ} {C ε r : ℝ} {B : ℝ → ℝ}

private theorem selected_cylinder
    (hsel : HasGaussianBlowupSelection flow ρ 0 1 k t S W (limitMass (-1)) Λ C B) (n : ℕ) :
    IsEmbedding (S n).position ∧ range (S n).position = cylinder (Real.sqrt (-2*t n)) := by
  have hk := hsel.1.1 n
  obtain ⟨_,ht,he,_⟩ := hsel.1.2.2.2.1 n
  let R := radius (1 + k n ^ 2 * t n)
  have hR : 0 < R := radius_pos ht.2
  let e : E ≃ₜ E := Homeomorph.smulOfNeZero (k n)⁻¹ (inv_ne_zero hk.ne')
  have heq : (S n).position = e ∘ slice R := by
    rw [he]
    funext x
    simp only [parabolicMaterialPosition,sub_zero]
    rfl
  rw [heq,range_comp,range_slice hR]
  refine ⟨e.isEmbedding.comp (closedEmbedding hR).isEmbedding,?_⟩
  ext z
  rw [mem_image_iff_of_inverse (f := e) (g := e.symm) e.left_inv e.right_inv]
  have he' (z : E) : e.symm z = k n • z := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (inv_smul_smul₀ hk.ne' z).symm
  rw [he']
  change (k n*z 0)^2+(k n*z 1)^2 = R^2 ↔ z 0^2+z 1^2 = Real.sqrt (-2*t n)^2
  have hsq : R^2 = k n^2 * (-2*t n) := by
    unfold R radius
    rw [Real.sq_sqrt (by linarith [ht.2])]
    ring
  rw [hsq,Real.sq_sqrt (by linarith [(hsel.1.2.2.2.1 n).1]),mul_pow,mul_pow,← mul_add]
  exact mul_right_inj' (by positivity : k n^2 ≠ 0)

private theorem whole_cylinder_cut
    (hsel : HasGaussianBlowupSelection flow ρ 0 1 k t S W (limitMass (-1)) Λ C B)
    {n m : ℕ} {u η : ℝ} (hu : u ∈ Ioc 0 1) {U : Fin m → Set M}
    (h : IsOpenDiskPartition (S n) (flow (0,p)) u η U) (j : Fin m) :
    U j = (S n).position ⁻¹' ball (flow (0,p)) u := by
  obtain ⟨hemb,hrange⟩ := selected_cylinder hsel n
  have hp : flow (0,p) ∈ cylinder (radius 0) := (range_slice (radius_pos zero_lt_one)) ▸
    Set.mem_range_self p
  have hc : IsPreconnected ((S n).position ⁻¹' ball (flow (0,p)) u) := by
    rw [← hemb.isInducing.isPreconnected_image,image_preimage_eq_inter_range,inter_comm,hrange]
    have hpos := (hsel.1.2.2.2.1 n).1
    refine cylinder_cap_preconnected ?_ (Real.sqrt_pos.mpr (by linarith)) hu
    change flow (0,p) 0 ^ 2 + flow (0,p) 1 ^ 2 = radius 0 ^ 2 at hp
    simpa [radius] using hp
  obtain ⟨_,_,⟨d⟩,_,hd,_⟩ := h.2.2.2.2 j
  obtain ⟨x,hx⟩ := d.symm ⟨0,mem_ball_self (by norm_num)⟩
  have hs : U j ⊆ (S n).position ⁻¹' ball (flow (0,p)) u := h.2.1 ▸ subset_iUnion U j
  exact hs.antisymm ((hc.subset_connectedComponentIn (hs hx) (Subset.refl _)).trans
    (hd x hx).ge)

private theorem one_label
    (hsel : HasGaussianBlowupSelection flow ρ 0 1 k t S W (limitMass (-1)) Λ C B)
    {n m : ℕ} {u η : ℝ} (hu : u ∈ Ioc 0 1) {U : Fin m → Set M}
    (h : IsOpenDiskPartition (S n) (flow (0,p)) u η U) (hm : 0 < m) :
    m = 1 := by
  let j : Fin m := ⟨0,hm⟩
  obtain ⟨d⟩ := (h.2.2.2.2 j).2.2.1
  obtain ⟨x,hx⟩ := d.symm ⟨0,mem_ball_self (by norm_num)⟩
  have hsub : Subsingleton (Fin m) := by
    constructor
    intro a b
    by_contra hab
    have he (l : Fin m) : U j = U l :=
      (whole_cylinder_cut hsel hu h j).trans (whole_cylinder_cut hsel hu h l).symm
    exact disjoint_left.mp (h.1 hab) (he a ▸ hx) (he b ▸ hx)
  exact le_antisymm (by simpa using Fintype.card_le_one_iff_subsingleton.mpr hsub) hm

/-- A single common mark on the full cap. Its open material disk, measured
spatial image and projected chart are tested at their actual scales. -/
@[expose] public def HasCylinderWindow {X : Type*} (S : ℕ → ProperImmersedSurfaceSlice M E)
    (W : Measure (SurfaceVarifoldPoint E)) (t : ℕ → ℝ) (Q : Set E) (θ : E → ℝ)
    (f : X → E) (A : EmbeddedShrinkerChartAtlas E) (p : M) (r ε : ℝ) : Prop :=
  let z := flow (0,p)
  ∃ s ∈ Ioo (r/4) (r/2), ∃ (V : Fin 1 → Measure (SurfaceVarifoldPoint E))
    (φ : ℕ → ℕ) (u : ℕ → ℝ) (U : ℕ → Fin 1 → Set M),
    StrictMono φ ∧ Tendsto u atTop (𝓝 s) ∧
    (∀ i, u i ∈ Ioo (r/4) (r/2) ∧ IsOpenDiskPartition (S (φ i)) z (u i) (windowExcess 8 ε) (U i) ∧
      U i 0 = (S (φ i)).position ⁻¹' ball z (u i) ∧
      (S (φ i)).position '' U i 0 = cylinder (Real.sqrt (-2*t (φ i))) ∩ ball z (u i)) ∧
    VagueMeasureTendsto (fun i ↦ (S (φ i)).partVarifold (U i 0)) atTop (V 0) ∧
    VagueMeasureTendsto (fun i ↦ (μHE[2] : Measure E).restrict
      (cylinder (Real.sqrt (-2*t (φ i))) ∩ ball z (u i))) atTop (surfaceVarifoldMass (V 0)) ∧
    V 0 = W.restrict (Prod.fst ⁻¹' ball z s) ∧
    surfaceVarifoldMass (V 0) = (limitMass (-1)).restrict (ball z s) ∧
    (∀ x ∈ ball z s, ∀ b ∈ Ioc (0:ℝ) s,
      (surfaceVarifoldMass (V 0)).real (ball x b) / (Real.pi*b^2) ≤ 1+windowExcess 8 ε) ∧
    HasAtlasGraphDisks W (limitMass (-1)) Q θ f A z r (s/819200) (coeff*ε) V ∧
    HasConcentricGraphDisks W z r (s/819200) (coeff*ε^(1/72:ℝ)) V ∧
    θ z = 1 ∧ Nat.card (f ⁻¹' {z}) = 1 ∧ Nat.card (A.immersion ⁻¹' {z}) = 1

omit [TopologicalSpace X] in
/-- Connectedness of the genuine cylinder cap discards even the possibility
of outer labels missing the center. In three dimensions the exponent
derived from the preceding parameter in (23) is `1/72`. -/
public theorem single_cylinder_window
    (hsel : HasGaussianBlowupSelection flow ρ 0 1 k t S W (limitMass (-1)) Λ C B)
    (hm : surfaceVarifoldMass W = limitMass (-1))
    (h : HasMarkedGraphDisks S W (limitMass (-1)) Q θ f A 8 (flow (0,p)) r ε)
    (hr : r ∈ Ioc 0 1) (hε : ε ∈ Ioc 0 1) : HasCylinderWindow S W t Q θ f A p r ε := by
  obtain ⟨n,hn,_,s,hs,V,φ,u,U,hφ,hu,hi,hv,hμ,hW,hν,ha,hg⟩ := h.open_components hsel hm
  have ht (i) : u i ∈ Ioc 0 1 := by
    obtain ⟨h₁,h₂⟩ := (hi i).1
    constructor <;> linarith [hr.1,hr.2]
  have h₁ := one_label hsel (ht 0) (hi 0).2 hn
  subst n
  have he (i) := whole_cylinder_cut hsel (ht i) (hi i).2 0
  have hc (i) : (S (φ i)).position '' U i 0 =
      cylinder (Real.sqrt (-2*t (φ i))) ∩ ball (flow (0,p)) (u i) := by
    rw [he,image_preimage_eq_inter_range,inter_comm,(selected_cylinder hsel _).2]
  have hμ' := hμ 0
  simp_rw [hc] at hμ'
  simp only [Fin.sum_univ_one] at hW hν
  refine ⟨s,hs,V,φ,u,U,hφ,hu,fun i ↦ ⟨(hi i).1,(hi i).2,he i,hc i⟩,hv 0,hμ',
    hW,hν,ha 0,hg,hg.disks.rpow (by norm_num) hε (by norm_num),?_⟩
  have hp : flow (0,p) ∈ ball (flow (0,p)) (s/819200) :=
    mem_ball_self (by linarith [hr.1,hs.1])
  obtain ⟨hA,hf,hθ⟩ := hg.fibers _ ⟨mem_support p,hp⟩
  have hk : flow (0,p) ∈ (surfaceVarifoldMass W).support := hm.symm ▸ mem_support p
  obtain ⟨j,hj,_⟩ := mem_iUnion.mp (hg.disks.2.1 ▸
    (show flow (0,p) ∈ (surfaceVarifoldMass W).support ∩ ball (flow (0,p)) (s/819200) from ⟨hk,hp⟩))
  let Z := {j : Fin 1 // flow (0,p) ∈ (surfaceVarifoldMass (V j)).support}
  let : Nonempty Z := ⟨⟨j,hj⟩⟩
  have ht' : θ (flow (0,p)) = 1 := by
    rw [hθ, show Nat.card Z = 1 from Nat.card_eq_one_iff_unique.mpr
      ⟨inferInstance,inferInstance⟩,Nat.cast_one]
  exact ⟨ht',by exact_mod_cast hf.trans ht',by exact_mod_cast hA.trans ht'⟩

end LeanGeometry.Ilmanen1995.ShrinkingCylinder
