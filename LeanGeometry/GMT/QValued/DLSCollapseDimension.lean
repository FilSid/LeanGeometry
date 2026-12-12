module

public import LeanGeometry.GMT.QValued.DLSTangentCovers
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Hausdorff dimension of the full-multiplicity set

DLS Proposition 3.22. Induct on the codimension of a translation
symmetry space. A blow-up at a zero outside that space inherits the
old symmetries and gains an independent translation direction.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {x : Source m} {α : ℝ} {ρ : ℕ → ℝ}
local notation "X" => Source m
local notation "Z" => Sym (Source n) Q
local notation "o" => Sym.replicate Q (0:Source n)
local notation "𝓝₊" => 𝓝[>] (0:ℝ)

theorem dls_blowup_preserves_symmetries (V : Submodule ℝ X)
    (hV : ∀ y, ∀ z ∈ V, f (y + z) = f y)
    (ht : TendstoLocallyUniformly (fun j => dlsBlowup f x (ρ j)) g atTop) :
    ∀ y, ∀ z ∈ V, g (y + z) = g y := by
  intro y z hz
  have h (w : X) := (tendstoLocallyUniformly_iff_forall_isCompact.mp ht {w}
    isCompact_singleton).tendsto_at (mem_singleton w)
  refine tendsto_nhds_unique (h (y+z)) ((h y).congr' ?_)
  filter_upwards with j
  rw [dlsBlowup,dlsBlowup,smul_add,← add_assoc,hV _ _ (V.smul_mem (ρ j) hz)]

private theorem dim_symmetry (V : Submodule ℝ X) :
    dimH (V : Set X) = (Module.finrank ℝ V : ℝ≥0∞) := by
  have he : (Subtype.val : V → X) '' univ = (V : Set X) := by ext; simp
  rw [← he,isometry_subtype_coe.dimH_image,Real.dimH_univ_eq_finrank]

variable [NeZero m] [NeZero n] [NeZero Q]

private theorem symmetry_step (hm : 2 ≤ m)
    (hf : IsDLSTangent f α) (hc : ∀ y, sheetBarycenter (f y) = 0)
    (V : Submodule ℝ X) (hV : ∀ y, ∀ z ∈ V, f (y + z) = f y)
    (hx : x ∉ V) (hz : f x = o) (hr : Tendsto ρ atTop 𝓝₊) :
    ∃ (d : ℕ → ℕ) (g : X → Z) (β : ℝ) (W : Submodule ℝ X),
      StrictMono d ∧ IsDLSTangent g β ∧ (∀ y, sheetBarycenter (g y) = 0) ∧
      TendstoLocallyUniformly (fun j => dlsBlowup f x (ρ (d j))) g atTop ∧
      Module.finrank ℝ V < Module.finrank ℝ W ∧ ∀ y, ∀ z ∈ W, g (y + z) = g y := by
  let R := ‖x‖ + 1
  have hR : 0 < R := by unfold R; positivity
  have hD : 0 < dlsBallEnergy f 0 R := by rw [hf.energy R hR]; positivity
  have hmem : x ∈ ball (0:X) R := by rw [mem_ball,dist_zero_right]; exact lt_add_one _
  have hh : IsDLSHomogeneous f 0 R α := by
    intro y _ s hs _
    simpa only [sub_zero,zero_add] using hf.homogeneous y s hs
  obtain ⟨β,_,h,hall⟩ := dls_cylindrical_blowup hm
    (hf.minimizing ⟨ball (0:X) R,isOpen_ball⟩ isBounded_ball)
    hf.continuous.continuousOn hh hD hmem hz
  obtain ⟨d,g,hd,ht,hg⟩ := h.2 ρ hr
  let W := V ⊔ Submodule.span ℝ {x}
  have hs : V < W := lt_of_le_of_ne le_sup_left (fun he =>
    hx (he.symm ▸ (show x ∈ W from
      (le_sup_right : Submodule.span ℝ {x} ≤ W) (Submodule.mem_span_singleton_self x))))
  refine ⟨d,g,β,W,hd,hg,dls_blowup_centered (ρ:=ρ ∘ d) hc ht,ht,
    Submodule.finrank_lt_finrank_of_lt hs,?_⟩
  have hax := (hall (ρ ∘ d) g (hr.comp hd.tendsto_atTop) ht).2.2
  intro y z hz'
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hz'
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [← add_assoc,hax,dls_blowup_preserves_symmetries (ρ:=ρ ∘ d) V hV ht _ _ hv]

private theorem tangent_dim_aux (hm : 2 ≤ m) (k : ℕ) (hf : IsDLSTangent f α)
    (hc : ∀ y, sheetBarycenter (f y) = 0)
    (V : Submodule ℝ X) (hV : ∀ y, ∀ z ∈ V, f (y + z) = f y)
    (hk : m ≤ Module.finrank ℝ V + k) :
    dimH {y | f y = o} ≤ (m:ℝ≥0∞) - 2 := by
  induction k generalizing f α V with
  | zero =>
    have := hf.invariance_dim_lt hc V hV
    omega
  | succ k ih =>
    have hdim := hf.invariance_dim_lt hc V hV
    let A := {x | f x = o ∧ x ∉ V}
    have hs : {y | f y = o} ⊆ (V : Set X) ∪ A :=
      fun y hy => or_iff_not_imp_left.mpr fun h => ⟨hy,h⟩
    refine (dimH_mono hs).trans ?_
    rw [dimH_union,dim_symmetry]
    refine max_le ?_ (dls_dimH_of_tangents (f:=f) (fun _ hx => hx.1) ?_)
    · have he : (m:ℝ≥0∞) - 2 = ((m-2 : ℕ):ℝ≥0∞) := by
        obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hm
        rw [hd,Nat.add_sub_cancel_left,Nat.cast_add,Nat.cast_ofNat,
          ENNReal.add_sub_cancel_left (by norm_num)]
      rw [he]
      exact Nat.cast_le.mpr (by omega)
    intro x hx ρ hr
    obtain ⟨d,g,β,W,hd,hg,hc',ht,hrank,hw⟩ := symmetry_step hm hf hc V hV hx.2 hx.1 hr
    exact ⟨d,g,hd,hg.continuous,ht,ih hg hc' W hw (by omega)⟩

theorem IsDLSTangent.zero_dim_le (hf : IsDLSTangent f α) (hm : 2 ≤ m)
    (hc : ∀ y, sheetBarycenter (f y) = 0) :
    dimH {y | f y = o} ≤ (m:ℝ≥0∞) - 2 := by
  refine tangent_dim_aux hm m hf hc ⊥ ?_ (by omega)
  intro y z hz
  have he : z = 0 := by simpa using hz
  rw [he,add_zero]

theorem IsDLSCenteredMinimizer.zero_dim_le (hf : IsDLSCenteredMinimizer Ω f) (hm : 2 ≤ m) :
    dimH {y | y ∈ (Ω : Set X) ∧ f y = o} ≤ (m:ℝ≥0∞) - 2 := by
  refine dls_dimH_of_tangents (f:=f) (fun _ hx => hx.2) ?_
  intro x hx ρ hr
  obtain ⟨_,_,h⟩ := hf.blowup hm hx.1 hx.2
  obtain ⟨d,g,hd,ht,hg⟩ := h.2 ρ hr
  exact ⟨d,g,hd,hg.continuous,ht,hg.zero_dim_le hm
    (dls_blowup_centered (ρ:=ρ ∘ d) hf.centered ht)⟩

/-- DLS Proposition 3.22 for continuous representatives on connected
open sets. The sharper planar conclusion is in dls_proposition_3_22_planar. -/
theorem dls_proposition_3_22 (hm : 2 ≤ m) (hΩ : IsPreconnected (Ω : Set X))
    (hmin : IsDirMinimizing Ω f) (hc : ContinuousOn f Ω) :
    (∃ ζ : X → Source n, HarmonicOnNhd ζ (Ω : Set X) ∧
      ∀ y ∈ (Ω : Set X), f y = Sym.replicate Q (ζ y)) ∨
    (IsClosed ((Subtype.val : Ω → X) ⁻¹' dlsFullMultiplicity Ω f) ∧
      dimH (dlsFullMultiplicity Ω f) ≤ (m:ℝ≥0∞) - 2) := by
  rcases dls_full_multiplicity_reduction hΩ hmin hc with h|⟨hclosed,he,h⟩
  · exact .inl h
  exact .inr ⟨hclosed,he.symm ▸ h.zero_dim_le hm⟩

end LeanGeometry.QValued
