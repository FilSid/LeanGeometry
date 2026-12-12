module

public import LeanGeometry.GMT.QValued.DLSIntrinsicTrace
import LeanGeometry.GMT.QValued.DLSVariationLocal
import LeanGeometry.GMT.QValued.DLSBlowup
import LeanGeometry.GMT.QValued.DLSJoin

/-! # Energy accounting for two boundary layers and a constant middle -/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology Topology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {d n Q : ℕ} {a R r ε F G D : ℝ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "Z" => Sym (Source n) Q
local notation "𝒜" => dlsAnnulus (0:X) a R
local notation "μA" => volume.restrict (𝒜 : Set X)
local notation "M" => ((d+1:ℕ):ℝ)
local notation "E" => dlsIntrinsicEnergyCost Q
variable {f g : sphere (0:Source (d+1)) 1 → Sym (Source n) Q}

private theorem annulus_split (ha : a < r) (hr : 0 < r) (hR : r < R) :
    μA = volume.restrict (dlsAnnulus (0:X) a r : Set X) +
      volume.restrict (dlsAnnulus (0:X) r R : Set X) := by
  have h : Disjoint (dlsAnnulus (0:X) a r : Set X) (dlsAnnulus (0:X) r R : Set X) :=
    disjoint_left.mpr fun _ hx hy => hy.2 (ball_subset_closedBall hx.1)
  rw [← Measure.restrict_union h (dlsAnnulus (0:X) r R).isOpen.measurableSet]
  apply Measure.restrict_congr_set
  filter_upwards [compl_mem_ae_iff.mpr (volume.addHaar_sphere_of_ne_zero (0:X) hr.ne')]
    with y hy
  have hn : dist y 0 ≠ r := hy
  apply propext
  change dist y 0 < R ∧ ¬ dist y 0 ≤ a ↔
    (dist y 0 < r ∧ ¬ dist y 0 ≤ a) ∨ dist y 0 < R ∧ ¬ dist y 0 ≤ r
  constructor
  · intro h
    rcases lt_or_gt_of_ne hn with hl|hl
    · exact Or.inl ⟨hl,h.2⟩
    exact Or.inr ⟨h.1,hl.not_ge⟩
  rintro (h|h)
  · exact ⟨h.1.trans hR,h.2⟩
  exact ⟨h.1,fun he => h.2 (he.trans ha.le)⟩

/-- Additivity across an intermediate sphere, including dimension two. -/
theorem HasDirichletEnergy.annulus_split {u : X → Z}
    (hu : HasDirichletEnergy 𝒜 u D) (ha : a < r) (hr : 0 < r) (hR : r < R) :
    ∃ D₁ D₂, HasDirichletEnergy (dlsAnnulus (0:X) a r) u D₁ ∧
      HasDirichletEnergy (dlsAnnulus (0:X) r R) u D₂ ∧ D = D₁ + D₂ := by
  have hb : IsBounded (𝒜 : Set X) := isBounded_ball.subset sdiff_subset
  have hl : dlsAnnulus (0:X) a r ≤ 𝒜 :=
    sdiff_subset_sdiff (ball_subset_ball hR.le) Subset.rfl
  have hu' : dlsAnnulus (0:X) r R ≤ 𝒜 :=
    sdiff_subset_sdiff Subset.rfl (closedBall_subset_closedBall ha.le)
  obtain ⟨hu,b,hb',rfl⟩ := hu
  have h₁ := hb'.mono (Ω:=𝒜) hb one_le_two hl
  have h₂ := hb'.mono (Ω:=𝒜) hb one_le_two hu'
  refine ⟨_,_,⟨hu.mono (SetLike.coe_subset_coe.mpr hl),b,h₁,rfl⟩,
    ⟨hu.mono (SetLike.coe_subset_coe.mpr hu'),b,h₂,rfl⟩,?_⟩
  rw [LeanGeometry.QValued.annulus_split ha hr hR]
  exact integral_add_measure (integrable_finsetSum _ fun j _ => (h₁.1.1 j).1.integrable_sq)
    (integrable_finsetSum _ fun j _ => (h₂.1.1 j).1.integrable_sq)

variable [NeZero Q]

private theorem double_mem (hd : 2 ≤ d+1) (ha : 0 < a) (h : 2*a < 1/2)
    (hf : MemSphereSobolev 2 f) (hg : MemSphereSobolev 2 g) (T : Z) :
    MemMetricSobolev (dlsAnnulus (0:X) a 1) 2 (dlsDoubleShellPath a f g T) := by
  let U := dlsAnnulus (0:X) a 1
  have hb : IsBounded (U : Set X) := isBounded_ball.subset sdiff_subset
  have hh : IsDLSShell (0:X) a 1 U := IsDLSShell.annulus _ ha.le (by linarith)
  obtain ⟨b,hb'⟩ := (hf.radial hd hh (Or.inr ha)).2.2
  obtain ⟨c,hc⟩ := (hg.radial hd hh (Or.inr ha)).2.2
  obtain ⟨d',hd'⟩ := (dls_constant_energy (U:=U) hb T).1.2.2
  have hi := hb'.intrinsic_path hb one_le_two hd'
    (dlsShellTime_lipschitz (show a < 2*a by linarith))
  exact (hi.intrinsic_path hb one_le_two hc
    (dlsShellTime_lipschitz (show (1:ℝ)/2 < 1 by norm_num))).memMetric one_le_two

private theorem inside {y : X} (ha : 0 < a) (hy : 2*a ≤ dist y (0:X)) (T : Z) :
    dlsShellPath a (2*a) f (fun _ => T) y = T := by
  unfold dlsShellPath
  exact dlsIntrinsicPath_end ((le_div_iff₀ (by linarith : 0 < 2*a-a)).mpr (by linarith)) _ _

private theorem outside {y : X} (hy : dist y (0:X) ≤ 1/2) (T : Z) :
    dlsDoubleShellPath a f g T y = dlsShellPath a (2*a) f (fun _ => T) y := by
  unfold dlsDoubleShellPath
  exact dlsIntrinsicPath_start (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy)
    (by norm_num)) _ _

/-- Only the two layers contribute to the total energy. -/
theorem dlsDoubleShellPath_energy (hd : 2 ≤ d+1) (ha : 0 < a) (h : 2*a < 1/2)
    (hf : MemSphereSobolev 2 f) (hg : MemSphereSobolev 2 g) (T : Z)
    (hF : HasDirichletEnergy (dlsAnnulus (0:X) a (2*a)) (dlsShellPath a (2*a) f (fun _ => T)) F)
    (hG : HasDirichletEnergy (dlsAnnulus (0:X) (1/2) 1) (dlsShellPath (1/2) 1 (fun _ => T) g) G) :
    HasDirichletEnergy (dlsAnnulus (0:X) a 1) (dlsDoubleShellPath a f g T) (F+G) := by
  have hb (a R : ℝ) : IsBounded (dlsAnnulus (0:X) a R : Set X) :=
    isBounded_ball.subset sdiff_subset
  obtain ⟨D,hD,-⟩ := (double_mem hd ha h hf hg T).existsUnique_dirichletEnergy
    (dlsAnnulus (0:X) a 1).isOpen (hb a 1)
  have hp : 0 < 2*a := by positivity
  obtain ⟨D₁,D₂,h₁,h₂,h₁₂⟩ := hD.annulus_split (r:=2*a) (by linarith) hp (by linarith)
  obtain ⟨D₃,D₄,h₃,h₄,h₃₄⟩ := h₂.annulus_split h (by norm_num) (by norm_num)
  have he₁ : D₁ = F := by
    apply h₁.unique
    apply hF.congr_ae
    filter_upwards [ae_restrict_mem (dlsAnnulus (0:X) a (2*a)).isOpen.measurableSet] with y hy
    exact (outside ((mem_ball.mp hy.1).le.trans h.le) T).symm
  have he₃ : D₃ = 0 := by
    apply h₃.unique
    apply (dls_constant_energy (U:=dlsAnnulus (0:X) (2*a) (1/2)) (hb _ _) T).congr_ae
    filter_upwards [ae_restrict_mem (dlsAnnulus (0:X) (2*a) (1/2)).isOpen.measurableSet] with y hy
    have hy' : 2*a < dist y 0 := lt_of_not_ge hy.2
    exact ((outside (mem_ball.mp hy.1).le T).trans (inside ha hy'.le T)).symm
  have he₄ : D₄ = G := by
    apply h₄.unique
    apply hG.congr_ae
    filter_upwards [ae_restrict_mem (dlsAnnulus (0:X) (1/2) 1).isOpen.measurableSet] with y hy
    have hy' : 1/2 < dist y 0 := lt_of_not_ge hy.2
    rw [dlsDoubleShellPath,inside ha (h.trans hy').le]
    rfl
  rwa [h₁₂,h₃₄,he₁,he₃,he₄,zero_add] at hD

end LeanGeometry.QValued
