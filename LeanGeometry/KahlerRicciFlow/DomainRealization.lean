module

public import LeanGeometry.KahlerRicciFlow.PotentialDomain
import all LeanGeometry.KahlerRicciFlow.PotentialDomain
import LeanGeometry.Analysis.PDE.UniformSpatialJets
import Mathlib.Topology.Order.ProjIcc

/-!
# Evaluation and differentiation on the zero-initial potential domain
-/

public section
namespace KAWA
open Set Filter LeanGeometry Matrix
open scoped Topology Manifold ContDiff BoundedContinuousFunction ENNReal Matrix.Norms.Elementwise
noncomputable section

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1500000

local notation "J" => Icc (0 : ℝ) 1
local notation "clip" => (projIcc (0 : ℝ) 1 zero_le_one)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {α : ℝ}
local notation "G" => (chartForcing s e K α)
local notation "P" => ChartPoints s K
local notation "H" => (chartPieces s K α)
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "D" => (potentialDomain s e K U α)
local notation "Q" => JetPoints s U

/-- The underlying function, constantly extended outside the cylinder. -/
@[expose] def potentialValue (u : D) (p : X × ℝ) : ℝ := u.val.1 (p.1,clip p.2)

/-- The bounded time derivative on the cylinder. -/
@[expose] def potentialTime : D →L[ℝ] G where
  toFun := fun u ↦ u.val.2.1
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl
  cont := continuous_subtype_val.snd.fst

private theorem zero_values (u : D) (hu : ∀ x, ∀ t ∈ J, potentialValue u (x,t) = 0) :
    u.val.1 = 0 := by
  ext ⟨x,t⟩
  have h := hu x t t.property
  unfold potentialValue at h
  dsimp only at h
  rw [projIcc_of_mem _ t.property] at h
  exact h

/-- The values determine every jet. In particular the graph norm introduces
no extra zero modes on boundaries or overlaps. -/
theorem potentialValue_eq_zero (u : D)
    (hu : ∀ x, ∀ t ∈ J, potentialValue u (x,t) = 0) : u = 0 := by
  have h0 := zero_values u hu
  have h1 : u.val.2.1 = 0 := by
    apply holderGraph.ext
    rintro ⟨x,t⟩
    have h := (u.property.1 x).2 t
    rw [h0] at h
    exact (h.derivWithin (uniqueDiffOn_Icc zero_lt_one t.val t.property)).symm.trans
      ((hasDerivWithinAt_const _ _ (0 : ℝ)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one t.val t.property))
  have h2 : u.val.2.2.1 = 0 := by
    apply BoundedContinuousFunction.ext
    rintro ⟨i,t,z⟩
    have h := (u.property.2.1 i t z z.property).1
    rw [h0, jetSlice_mem _ _ _ _ z.property] at h
    exact h.unique (hasFDerivAt_const (0 : ℝ) z.val)
  have h3 : u.val.2.2.2.1 = 0 := by
    apply BoundedContinuousFunction.ext
    rintro ⟨i,t,z⟩
    have h := (u.property.2.1 i t z z.property).2
    rw [h2, jetSlice_mem _ _ _ _ z.property] at h
    have he : jetSlice (0 : JetField s U (V →L[ℝ] ℝ)) i t = 0 := by
      funext y
      simp [jetSlice]
    rw [he] at h
    exact h.unique (hasFDerivAt_const (0 : V →L[ℝ] ℝ) z.val)
  refine Subtype.ext (Prod.ext h0 (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 ?_))))
  funext i j
  apply Prod.ext <;> apply holderGraph.ext <;> intro p
  · have h := (u.property.2.2 p i j).1
    rw [h3] at h
    simp [jetSlice,leviMatrix,leviValue] at h
    exact h
  · have h := (u.property.2.2 p i j).2
    rw [h3] at h
    simp [jetSlice,leviMatrix,leviValue] at h
    exact h

/-- Positive time derivatives are taken from the left, with the terminal
time included. -/
theorem potentialTime_spec (u : D) (x : X) (t : ↥J) (ht : 0 < t.val) :
    HasDerivWithinAt (fun r ↦ potentialValue u (x,r))
      (u.val.2.1.val.1 (x,t)) (Iio t.val) t.val := by
  apply ((u.property.1 x).2 t).mono_of_mem_nhdsWithin
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht), self_mem_nhdsWithin]
    with r hr hr' using ⟨le_of_lt hr,(le_of_lt hr').trans t.property.2⟩

private theorem spatial_spec (ho : ∀ i, IsOpen (U i)) (u : D) (i : ↥s) (t : ↥J) (z : V)
    (hz : z ∈ U i) :
    let f := fun y ↦ potentialValue u (y,t.val)
    ContDiffAt ℝ 2 (f ∘ (e i).val.symm) z ∧
      chartLevi f (e i) z = leviMatrix (jetSlice u.val.2.2.2.1 i t z) := by
  let a := fun y ↦ u.val.1 ((e i).val.symm y,t)
  let b := jetSlice u.val.2.2.1 i t
  let c := jetSlice u.val.2.2.2.1 i t
  have hd (y : V) (hy : y ∈ U i) : HasFDerivAt a (b y) y ∧ HasFDerivAt b (c y) y :=
    u.property.2.1 i t y hy
  have hder : fderiv ℝ a =ᶠ[𝓝 z] b :=
    ((ho i).eventually_mem hz).mono fun y hy ↦ (hd y hy).1.fderiv
  have hreg : ContDiffAt ℝ 2 a z :=
    (spatialJets_of_tendstoUniformlyOn (ho i)
      (fun _ y hy ↦ (hd y hy).1) (fun _ y hy ↦ (hd y hy).2)
      (fun _ ↦ jetSlice_cont u.val.2.2.2.1 i t)
      (fun _ _ ↦ tendsto_const_nhds) (jetSlice_lim tendsto_const_nhds i t)
      (jetSlice_lim tendsto_const_nhds i t) z hz).1
  dsimp only [potentialValue,chartLevi,Function.comp_def]
  rw [projIcc_of_mem _ t.property]
  exact ⟨hreg,congrArg leviMatrix
    ((hder.fderiv_eq (𝕜 := ℝ)).trans (hd z hz).2.fderiv)⟩

/-- A bounded pair of real and imaginary chart entry maps. -/
@[expose] def potentialEntry (i j : Fin n) : D →L[ℝ] ↥H × ↥H where
  toFun := fun u ↦ u.val.2.2.2.2 i j
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl
  cont := (continuous_apply j).comp ((continuous_apply i).comp
    continuous_subtype_val.snd.snd.snd.snd)

/-- The bounded components of the complex Levi Hessian agree with the
actual second derivatives of this potential in every chart piece. -/
theorem potentialEntry_spec (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (p : P) (u : D) (i j : Fin n) :
    let y := u.val.2.2.2.2 i j
    let a := chartLevi (fun x ↦ potentialValue u (x,p.2.val.1)) (e p.1) p.2.val.2
    y.1.val.1 p = (a i j).re ∧ y.2.val.1 p = (a i j).im := by
  dsimp only
  rw [(spatial_spec ho u p.1 ⟨p.2.val.1,p.2.property.1⟩ p.2.val.2 (hk _ p.2.property.2)).2]
  exact u.property.2.2 p i j

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- C² regularity holds in every chart, including on the boundaries of
the smaller closed coordinate patches. -/
theorem potentialValue_contDiffAt
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (u : D) (t : ℝ) (ht : t ∈ J) (j : Chart n X) (z : V) (hz : z ∈ j.val.target) :
    ContDiffAt ℝ 2 ((fun y ↦ potentialValue u (y,t)) ∘ j.val.symm) z := by
  have h : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ U i := by
    intro x
    obtain ⟨i,hi,hx,hz'⟩ := hc x
    exact ⟨i,hi,hx,hk i (interior_subset hz')⟩
  exact contDiffAt_of_cover _ h (fun i hi y hy ↦
    (spatial_spec ho u ⟨i,hi⟩ ⟨t,ht⟩ y hy).1) j z hz

end
end KAWA
