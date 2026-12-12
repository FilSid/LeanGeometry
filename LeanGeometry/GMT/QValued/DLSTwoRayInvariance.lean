module

public import LeanGeometry.GMT.QValued.DLSTwoRayRigidity
public import LeanGeometry.GMT.QValued.DLSCylindricalTangent

/-! # A centered tangent has at most m−2 independent symmetries -/

public section
noncomputable section
namespace LeanGeometry.QValued
open InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {x y : Source m} {r R α : ℝ}
local notation "X" => Source m
variable {K L : ℕ} {A B' : Sym (Source n) Q}
local notation "Y" => Source n
local notation "Z" => Sym Y Q
local notation "o" => Sym.replicate Q (0:Y)


/-- A normalized centered homogeneous tangent cannot be invariant by
translation along a hyperplane. This is the last dimension reduction
step and does not need any assertion about exceptional points on lines. -/
theorem IsDLSTangent.invariance_dim_lt [NeZero Q] [NeZero m]
    (ht : IsDLSTangent f α) (hc : ∀ y, sheetBarycenter (f y) = 0)
    (V : Submodule ℝ X) (hV : ∀ y, ∀ z ∈ V, f (y + z) = f y) :
    Module.finrank ℝ V + 1 < m := by
  obtain ⟨x,_,hx⟩ := ht.unit_energy.exists_nonzero
    (Ω:=⟨ball (0:X) 1,isOpen_ball⟩) isBounded_ball zero_lt_one
  have hx' : x ∉ V := fun hxV => hx (by simpa only [zero_add, ht.center] using hV 0 x hxV)
  let W := V ⊔ Submodule.span ℝ {x}
  have hs : V < W := lt_of_le_of_ne le_sup_left (fun he =>
    hx' (he.symm ▸ (show x ∈ W from
      (le_sup_right : Submodule.span ℝ {x} ≤ W) (Submodule.mem_span_singleton_self x))))
  by_contra! hdim
  have hw : W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq (W.finrank_le.antisymm _)
    rw [show Module.finrank ℝ X = m from finrank_euclideanSpace_fin]
    exact hdim.trans (Submodule.finrank_lt_finrank_of_lt hs)
  have h (y : X) : (∃ t : ℝ, 0 ≤ t ∧ f y = dilate t (f x)) ∨
      (∃ t : ℝ, 0 ≤ t ∧ f y = dilate t (f (-x))) := by
    have hy : y ∈ W := hw.symm ▸ Submodule.mem_top
    obtain ⟨z,hz,w,hw',rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hw'
    rw [add_comm,hV _ z hz]
    rcases lt_trichotomy s 0 with hneg|rfl|hpos
    · exact .inr ⟨(-s)^α,Real.rpow_nonneg (by linarith) _,
        by rw [← ht.homogeneous (-x) (-s) (by linarith),neg_smul,smul_neg,neg_neg]⟩
    · exact .inl ⟨0,le_rfl,by rw [zero_smul,ht.center,dls_dilate_at_zero]⟩
    · exact .inl ⟨s^α,Real.rpow_nonneg hpos.le _,ht.homogeneous x s hpos⟩
  cases m with
  | zero => exact NeZero.ne 0 rfl
  | succ m =>
    exact hx (dls_two_ray_rigidity ht.continuous ht.center
      (fun r => ht.minimizing _ isBounded_ball) rfl (hc (-x)) h)

theorem IsDLSTangent.not_planar_invariant [NeZero Q] {f : Source 2 → Z}
    (ht : IsDLSTangent f α) (hc : ∀ y, sheetBarycenter (f y) = 0)
    {w : Source 2} (hw : w ≠ 0)
    (h : ∀ (y : Source 2) (s : ℝ), f (y + s • w) = f y) : False := by
  have hv := ht.invariance_dim_lt hc (Submodule.span ℝ {w}) (by
    intro y z hz
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact h y s)
  rw [finrank_span_singleton hw] at hv
  omega

end LeanGeometry.QValued
