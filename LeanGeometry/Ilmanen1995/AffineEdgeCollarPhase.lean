module

public import LeanGeometry.Ilmanen1995.SmoothPeriodicBandPhase
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Edge coordinates in the normalized positive collar phase -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "Phase" => AddCircle (1 : ℝ)

private noncomputable def edgePhaseLinear {n η : ℝ} (hn : n ≠ 0) (hη : η ≠ 0) :
    Plane ≃L[ℝ] Plane where
  toFun q := (n*q.1,-η*q.2)
  invFun q := (q.1/n,q.2/(-η))
  left_inv := by
    intro q
    exact Prod.ext (by change (n*q.1)/n = q.1; field_simp)
      (by change (-η*q.2)/(-η) = q.2; field_simp)
  right_inv := by
    intro q
    exact Prod.ext (by change n*(q.1/n) = q.1; field_simp)
      (by change -η*(q.2/(-η)) = q.2; field_simp)
  map_add' := by
    intro p q
    exact Prod.ext (by change n*(p.1+q.1) = n*p.1+n*q.1; ring)
      (by change -η*(p.2+q.2) = -η*p.2 + -η*q.2; ring)
  map_smul' := by
    intro a q
    exact Prod.ext (by change n*(a*q.1) = a*(n*q.1); ring)
      (by change -η*(a*q.2) = a*(-η*q.2); ring)
  continuous_toFun := ((continuous_const.mul continuous_fst).prodMk
    (continuous_const.mul continuous_snd))
  continuous_invFun := ((continuous_fst.div_const _).prodMk (continuous_snd.div_const _))

/-- An actual normalized phase outside the finite seam set belongs to one
of the original open unit edge parameters. The endpoint phase at one has
the same mark as the endpoint at zero. -/
public theorem exists_fin_and_unit_open_phase {n : ℕ} (hn : 0 < n)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hMark : (x : Phase) ∉ range (fun i : Fin n ↦ (((i.val : ℝ)/(n : ℝ) : ℝ) : Phase))) :
    ∃ i : Fin n, (n : ℝ)*x-i.val ∈ Ioo (0 : ℝ) 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hx1 : x < 1 := by
    apply lt_of_le_of_ne hx.2
    intro h
    apply hMark
    let i : Fin n := ⟨0,hn⟩
    refine ⟨i,?_⟩
    change (((i.val : ℝ) / (n : ℝ) : ℝ) : Phase) = (x : Phase)
    have hi : i.val = 0 := rfl
    rw [hi,Nat.cast_zero,h,zero_div,AddCircle.coe_zero,AddCircle.coe_period]
  let y := (n : ℝ)*x
  have hy : 0 ≤ y := mul_nonneg hnR.le hx.1
  have hyn : y < (n : ℝ) := by
    dsimp [y]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hx1 hnR
  let i : Fin n := ⟨⌊y⌋₊,(Nat.floor_lt hy).mpr hyn⟩
  have hlo : (i.val : ℝ) ≤ y := Nat.floor_le hy
  have hhi : y < (i.val : ℝ)+1 := Nat.lt_floor_add_one y
  have hne : (i.val : ℝ) ≠ y := by
    intro h
    apply hMark
    refine ⟨i,congrArg (fun q : ℝ ↦ (q : Phase)) ?_⟩
    apply (div_eq_iff hnR.ne').mpr
    simpa only [y,mul_comm] using h
  exact ⟨i,sub_pos.mpr (lt_of_le_of_ne hlo hne), by change y-(i.val : ℝ) < 1; linarith⟩

/-- A smooth local edge displacement transfers to the global normalized
phase and signed trim depth by an invertible affine reparameterization.
The resulting smooth longitudinal chart and regular trace read exactly the
original phase of the normalized collar. -/
public theorem exists_smooth_longitudinal_readout_of_affine_edge_phase
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (e : OpenPartialHomeomorph P (Phase × ℝ)) {x h R n i η a : ℝ}
    (hx : ((x : Phase),h) ∈ e.target) (hh : h ∈ Ioo (-R) 0)
    (E : ℂ ≃L[ℝ] P) (hn : n ≠ 0) (hη : η ≠ 0)
    {g : Plane → ℂ} (hg : ContDiffAt ℝ 1 g (n*x-i, η*(a-h)))
    (D : Plane ≃L[ℝ] ℂ) (hD : HasFDerivAt g (D : Plane →L[ℝ] ℂ) (n*x-i, η*(a-h)))
    (hRead : g =ᶠ[𝓝 ((n*x-i, η*(a-h)) : Plane)]
      fun z ↦ E.symm (e.symm (((((i+z.1)/n : ℝ) : Phase)),a-z.2/η))) :
    let γ (t : ℝ) := e.symm ((t : Phase),h)
    let W₀ := {y ∈ e.source | (e y).2 ∈ Ioo (-R) 0}
    ∃ (W : Set P) (q : P → ℝ), IsOpen W ∧ γ x ∈ W ∧ W ⊆ W₀ ∧
      EqOn (fun y ↦ (q y : Phase)) (fun y ↦ (e y).1) W ∧
      q ∘ γ =ᶠ[𝓝 x] id ∧ ContDiffOn ℝ 1 q W ∧
      ∃ γ₀ : ℝ → P, ContDiff ℝ 1 γ₀ ∧ γ₀ =ᶠ[𝓝 x] γ := by
  let A := edgePhaseLinear hn hη
  let φ (z : Plane) := (n*z.1-i,η*(a-z.2))
  have hφ (z : Plane) : φ z = A z + (-i,η*a) := by
    apply Prod.ext
    · change n*z.1-i = n*z.1 + -i
      ring
    · change η*(a-z.2) = -η*z.2 + η*a
      ring
  have hφC : ContDiff ℝ 1 φ := by
    rw [funext hφ]
    exact A.toContinuousLinearMap.contDiff.add contDiff_const
  have hφD : HasFDerivAt φ (A : Plane →L[ℝ] Plane) (x,h) := by
    rw [funext hφ]
    exact A.toContinuousLinearMap.hasFDerivAt.add_const _
  let f := E ∘ g ∘ φ
  have hf : ContDiffAt ℝ 1 f (x,h) :=
    E.toContinuousLinearMap.contDiff.contDiffAt.comp (x,h) (hg.comp (x,h) hφC.contDiffAt)
  let L := (A.trans D).trans E
  have hDφ : HasFDerivAt g (D : Plane →L[ℝ] ℂ) (φ (x,h)) := hD
  have hfD : HasFDerivAt f (L : Plane →L[ℝ] P) (x,h) := by
    change HasFDerivAt (E.toContinuousLinearMap ∘ g ∘ φ)
      (E.toContinuousLinearMap.comp (D.toContinuousLinearMap.comp A.toContinuousLinearMap)) (x,h)
    exact E.toContinuousLinearMap.hasFDerivAt.comp (x,h) (hDφ.comp (x,h) hφD)
  have hfRead : f =ᶠ[𝓝 ((x,h) : Plane)] fun z ↦ e.symm ((z.1 : Phase),z.2) := by
    have hT : Tendsto φ (𝓝 ((x,h) : Plane)) (𝓝 ((n*x-i,η*(a-h)) : Plane)) :=
      hφC.continuous.continuousAt
    have h : ∀ᶠ z in 𝓝 ((x,h) : Plane), g (φ z) =
        E.symm (e.symm (((((i+(φ z).1)/n : ℝ) : Phase)),a-(φ z).2/η)) :=
      hT.eventually hRead
    filter_upwards [h] with z hz
    change E (g (φ z)) = _
    rw [hz,E.apply_symm_apply]
    have hFirst : (i+(φ z).1)/n = z.1 := by
      change (i+(n*z.1-i))/n = z.1
      apply (div_eq_iff hn).mpr
      ring
    have hSecond : a-(φ z).2/η = z.2 := by
      change a-η*(a-z.2)/η = z.2
      rw [mul_div_cancel_left₀ _ hη,sub_sub_cancel]
    rw [hFirst,hSecond]
  exact exists_smooth_longitudinal_readout_of_regular_periodicBand e hx hh hf hfRead L hfD

end LeanGeometry.Ilmanen1995
