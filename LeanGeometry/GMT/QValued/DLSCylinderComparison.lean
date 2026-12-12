module

public import LeanGeometry.GMT.QValued.DLSCylinderBlend
import LeanGeometry.GMT.QValued.DLSBlowup

/-!
# Comparison on long cylinders

For fixed base maps the energy of the interpolated competitor is the
energy of the length-zero profile plus the length times the energy of
the replacement. Letting the length grow forces base minimality.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {a b : ℝ} {U : Opens (Source m)}
local notation "X" => Source m
local notation "Y" => Source (m+1)
local notation "Z" => Sym (Source n) Q
local notation "μ" => volume.restrict (U : Set X)
local notation "ν" => volume.restrict (Ioo a b)
local notation "P" => ℝ × X
local notation "C" => (dlsCylCons (m:=m))
local notation "V" => dlsCylinder a b U
local notation "λV" => volume.restrict (dlsCylinder a b U : Set Y)
variable {N : ℕ} {ξ : Sym (Source n) Q → Source N} {ρ : Source N → Sym (Source n) Q}
  {K : ℝ≥0} {L : ℝ} {f g : Source m → Sym (Source n) Q}
local notation "W" => dlsCylinder (-2) (L+2) U

private theorem agree_bottom (hL : 0 ≤ L) :
    dlsCylBlend ξ ρ 0 f g =ᵐ[volume.restrict (dlsCylinder (-2) 0 U : Set Y)]
      dlsCylBlend ξ ρ L f g := by
  filter_upwards [ae_restrict_mem (dlsCylinder (-2) 0 U).isOpen.measurableSet] with y hy
  obtain ⟨⟨t,x⟩,rfl⟩ := (C).surjective y
  exact (dlsCylBlend_bottom hL ((dlsCylCons_mem _ _).mp hy).1.2.le x).symm

private theorem agree_top (hL : 0 ≤ L) :
    dlsCylBlend ξ ρ 0 f g ∘ dlsZoom (C (L,0)) one_pos
      =ᵐ[volume.restrict (dlsCylinder L (L+2) U : Set Y)] dlsCylBlend ξ ρ L f g := by
  filter_upwards [ae_restrict_mem (dlsCylinder L (L+2) U).isOpen.measurableSet] with y hy
  obtain ⟨⟨t,x⟩,rfl⟩ := (C).surjective y
  rw [Function.comp_apply,dlsCylCons_shift]
  exact (dlsCylBlend_top hL ((dlsCylCons_mem _ _).mp hy).1.1.le x).symm

private theorem agree_middle (hi : Function.LeftInverse ρ ξ) :
    dlsCylLift g =ᵐ[volume.restrict (dlsCylinder 0 L U : Set Y)] dlsCylBlend ξ ρ L f g := by
  filter_upwards [ae_restrict_mem (dlsCylinder 0 L U).isOpen.measurableSet] with y hy
  obtain ⟨⟨t,x⟩,rfl⟩ := (C).surjective y
  rw [dlsCylLift_cons]
  exact (dlsCylBlend_middle hi (Ioo_subset_Icc_self ((dlsCylCons_mem _ _).mp hy).1) x).symm

/-- The two caps contribute a single constant independent of L. -/
theorem dlsCylBlend_energy (hU : IsBounded (U : Set X))
    (hξ : LipschitzWith 1 ξ) (hρ : LipschitzWith K ρ) (hi : Function.LeftInverse ρ ξ)
    (hf : MemMetricSobolev U 2 f) {D : ℝ} (hg : HasDirichletEnergy U g D) :
    ∃ A : ℝ, ∀ L : ℝ, 0 ≤ L → HasDirichletEnergy (dlsCylinder (-2) (L+2) U)
      (dlsCylBlend ξ ρ L f g) (A + L*D) := by
  have h₀ := dlsCylBlend_sobolev hU hξ hρ hf hg.1 le_rfl
  rw [zero_add] at h₀
  obtain ⟨A,hA,-⟩ := h₀.existsUnique_dirichletEnergy (dlsCylinder (-2) 2 U).isOpen
    (dlsCylinder_bounded hU)
  obtain ⟨A₁,A₂,h₁,h₂,h₃⟩ := hA.cylSplit hU (c:=0) (by norm_num) (by norm_num)
  refine ⟨A,fun L hL => ?_⟩
  have hL' := dlsCylBlend_sobolev hU hξ hρ hf hg.1 hL
  obtain ⟨B,hB,-⟩ := hL'.existsUnique_dirichletEnergy (dlsCylinder (-2) (L+2) U).isOpen
    (dlsCylinder_bounded hU)
  obtain ⟨B₁,B₂,h₄,h₅,h₆⟩ := hB.cylSplit hU (c:=0) (by norm_num) (by linarith)
  obtain ⟨B₃,B₄,h₇,h₈,h₉⟩ := h₅.cylSplit hU hL (by linarith)
  have htop := h₂.cylShift L
  rw [add_zero] at htop
  have hmid := hg.cylLift hL hU
  rw [sub_zero] at hmid
  have he : A + L*D = B := by
    rw [h₆,h₉,h₃,h₄.unique (h₁.congr_ae (agree_bottom hL)),
      h₇.unique (hmid.congr_ae (agree_middle hi)),h₈.unique (htop.congr_ae (agree_top hL))]
    ring
  rwa [he]

/-- Any compactly supported improvement on the base would give an
improvement in a sufficiently long cylinder. -/
theorem dls_cylinder_comparison [NeZero Q] [NeZero n] (hU : IsBounded (U : Set X))
    (hm : ∀ Ω : Opens Y, IsBounded (Ω : Set Y) → IsDirMinimizing Ω (dlsCylLift f))
    {T : Set X} (hk : IsCompact T) (hs : T ⊆ (U : Set X)) (he : ∀ x ∉ T, g x = f x)
    {D E : ℝ} (hf : HasDirichletEnergy U f D) (hg : HasDirichletEnergy U g E) :
    D ≤ E := by
  obtain ⟨N,K,ξ,ρ,hξ,hρ,hi⟩ := dls_lipschitz_inverse Q n
  obtain ⟨A,hA⟩ := dlsCylBlend_energy hU hξ hρ hi hf.1 hg
  by_contra! hn
  obtain ⟨L,hL⟩ := exists_gt (max 0 (A / (D-E)))
  obtain ⟨h₀,h₁⟩ := max_lt_iff.mp hL
  have h₂ := (div_lt_iff₀ (sub_pos.mpr hn)).mp h₁
  obtain ⟨B,hB,hbest⟩ := hm (dlsCylinder (-2) (L+2) U) (dlsCylinder_bounded hU)
  have heq := hB.unique (hf.cylLift (by linarith) hU)
  have hle := hbest _ _ (hA L h₀.le) (dlsCylBlend_trace hU hξ hρ hi hf.1 hg.1 hk hs he h₀.le)
  linarith only [h₂,heq,hle,hf.nonneg]

end LeanGeometry.QValued
