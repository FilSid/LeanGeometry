module

public import LeanGeometry.GMT.QValued.DLSLineInterpolation
public import LeanGeometry.GMT.QValued.DLSLineFilling
public import LeanGeometry.GMT.QValued.DLSInterpolation
public import LeanGeometry.GMT.QValued.DLSFilling
public import LeanGeometry.GMT.QValued.DLSIntrinsicInterpolation

/-! # Interpolation and filling in all positive dimensions

DLS Lemmas 2.15 and 4.12 and Corollary 2.16. Boundary energies are
uniquely determined by Sobolev membership via
`MemSphereSobolev.existsUnique_sphereEnergy`, including on the zero-sphere.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology Topology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable (d Q n : ℕ) [NeZero Q]
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "Z" => Sym (Source n) Q
local notation "𝔹" => ball (0:X) 1

/-- Lemma 2.15 in every positive dimension. -/
theorem dls_lemma_2_15_all [NeZero n] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : X) (R ε : ℝ), 0 < R → 0 < ε → ε < 1 →
      ∀ (f g : S → Z) (F G : ℝ),
      HasSphereDirichletEnergy (R*(1-ε)) f F → HasSphereDirichletEnergy R g G →
      ∃ (h : X → Z) (D : ℝ), HasDirichletEnergy (dlsAnnulus x (R*(1-ε)) R) h D ∧
        HasSobolevTrace (dlsAnnulus x (R*(1-ε)) R) h (dlsAnnulusData x (R*(1-ε)) f g) ∧
        D ≤ C * ε * R * (F + G) +
          C / (ε*R) * (R^d * ∫ θ : S, matchingDist (f θ) (g θ)^2 ∂σ) := by
  by_cases hd : 2 ≤ d+1
  · exact dls_lemma_2_15 hd Q n
  have hd' : d = 0 := by omega
  subst d
  refine ⟨_,dlsIntrinsicEnergyCost_pos Q,fun x R ε hR he he' f g F G hf hg => ?_⟩
  have ha := mul_pos hR (sub_pos.mpr he')
  have hr := mul_lt_of_lt_one_right hR (sub_lt_self (1:ℝ) he)
  obtain ⟨h,D,hD,ht,hb⟩ := dls_line_annulus (x:=x) ha hr f g
  refine ⟨h,D,hD,ht,hb.trans_eq ?_⟩
  rw [hf.unique (dls_line_sphere_energy _ _),hg.unique (dls_line_sphere_energy _ _),
    add_zero,mul_zero,zero_add,show R-R*(1-ε)=ε*R by ring]
  simp

/-- Intrinsic Lemma 4.12 in every positive dimension. -/
theorem dls_lemma_4_12_all :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ (f g : S → Z) (F G : ℝ),
      HasSphereDirichletEnergy 1 f F → HasSphereDirichletEnergy 1 g G →
      ∃ (h : X → Z) (D : ℝ), HasDirichletEnergy (dlsAnnulus (0:X) (1-ε) 1) h D ∧
        HasSobolevTrace (dlsAnnulus (0:X) (1-ε) 1) h (dlsAnnulusData (0:X) (1-ε) f g) ∧
        D ≤ C * (ε * F + ε * G + ε⁻¹ * ∫ θ : S, matchingDist (f θ) (g θ)^2 ∂σ) := by
  by_cases hd : 2 ≤ d+1
  · exact dls_lemma_4_12_intrinsic hd Q n
  have hd' : d = 0 := by omega
  subst d
  refine ⟨_,dlsIntrinsicEnergyCost_pos Q,fun ε he he' f g F G hf hg => ?_⟩
  obtain ⟨h,D,hD,ht,hb⟩ := dls_line_annulus (x:=0) (sub_pos.mpr he') (sub_lt_self _ he) f g
  refine ⟨h,D,hD,ht,hb.trans_eq ?_⟩
  rw [hf.unique (dls_line_sphere_energy _ _),hg.unique (dls_line_sphere_energy _ _),
    mul_zero,add_zero,zero_add,sub_sub_cancel,div_eq_mul_inv,mul_assoc]

/-- Corollary 2.16 in every positive dimension. -/
theorem dls_corollary_2_16_all [NeZero n] :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : S → Z) (G : ℝ), HasSphereDirichletEnergy 1 g G →
      ∃ (h : X → Z) (D : ℝ), HasDirichletEnergy 𝔹 h D ∧
        HasSobolevTrace ⟨𝔹,isOpen_ball⟩ h (g ∘ dlsDirection 0) ∧
        D ≤ C * G + C * ∫ θ : S, matchingDist (g θ) (Sym.replicate Q 0) ^ 2 ∂σ := by
  by_cases hd : 2 ≤ d+1
  · exact dls_corollary_2_16 hd Q n
  have hd' : d = 0 := by omega
  subst d
  refine ⟨1,one_pos,fun g G hg => ?_⟩
  obtain ⟨h,D,hD,ht,hb⟩ := dls_line_filling g
  exact ⟨h,D,hD,ht,by simpa only [hg.unique (dls_line_sphere_energy _ _),
    mul_zero,zero_add,one_mul] using hb⟩

end LeanGeometry.QValued
