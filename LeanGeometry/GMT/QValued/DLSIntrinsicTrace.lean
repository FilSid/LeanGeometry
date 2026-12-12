module

public import LeanGeometry.GMT.QValued.DLSIntrinsicShell
public import LeanGeometry.GMT.QValued.DLSAnnulusTrace
import LeanGeometry.GMT.QValued.DLSComplexFilling

/-! # End traces of the intrinsic annular constructions -/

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
variable [NeZero Q]

/-- Simultaneous convergence in time and both endpoints. -/
theorem dlsIntrinsicPath_tendsto {ι : Type*} {l : Filter ι}
    {s : ι → ℝ} {u v : ι → Z} {A B : Z} {t : ℝ}
    (hs : Tendsto s l (𝓝 t)) (hu : Tendsto u l (𝓝 A)) (hv : Tendsto v l (𝓝 B)) :
    Tendsto (fun i => dlsIntrinsicPath (s i) (u i) (v i)) l (𝓝 (dlsIntrinsicPath t A B)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun i => (dist_triangle _ (dlsIntrinsicPath (s i) A B) _).trans
      (add_le_add (dlsIntrinsicPath_space _ _ _ _ _) (dlsIntrinsicPath_time _ _ _ _))) ?_
  have h := ((hu.dist (tendsto_const_nhds (x:=A))).add (hv.dist (tendsto_const_nhds (x:=B)))).const_mul
    (dlsCenterCost Q : ℝ)
  have h' := (((hs.sub_const t).abs.const_mul (2 * dlsCenterCost Q : ℝ)).mul_const
    (dist A B))
  simpa only [dist_self,sub_self,abs_zero,zero_add,mul_zero,zero_mul] using h.add h'

/-- After an inner transition over (a,2a), the map is constant up to
radius one half. The outer transition starts there. -/
@[expose] def dlsDoubleShellPath (a : ℝ) (f g : S → Z) (T : Z) (y : X) :=
  dlsIntrinsicPath ((dist y 0 - 1/2)/(1-1/2))
    (dlsShellPath a (2*a) f (fun _ => T) y) (g (dlsDirection 0 y))

omit [NeZero Q] in
private theorem radial_tendsto (hr : 0 < r) (θ : S) (Ω : Opens X) :
    Tendsto (fun y => dist y (0:X)) (dlsInteriorDensity Ω (0 + r • θ.val)) (𝓝 r) := by
  have h := (continuous_id.dist (continuous_const (y:=(0:X)))).continuousAt.tendsto.mono_left
    (dlsInteriorDensity_le_nhds Ω (0 + r • θ.val))
  simpa only [id_eq,dls_dist_polar _ hr.le θ] using h

theorem dlsShellPath_trace (ha : 0 < a) (hR : a < R)
    (hf : MemSphereSobolev 2 f) (hg : MemSphereSobolev 2 g)
    (hu : MemMetricSobolev (𝒜 : Set X) 2 (dlsShellPath a R f g)) :
    HasSobolevTrace 𝒜 (dlsShellPath a R f g) (dlsAnnulusData 0 a f g) := by
  apply dls_annulus_trace_of_density ha hR hu
  intro r hr he
  have h : IsDLSShell (0:X) a R 𝒜 := IsDLSShell.annulus _ ha.le hR
  filter_upwards [h.radial_density hr he hf,h.radial_density hr he hg] with θ h₁ h₂
  have hd := radial_tendsto hr θ 𝒜
  have ht := dlsIntrinsicPath_tendsto ((hd.sub_const a).div_const (R-a)) h₁ h₂
  have hh : dlsIntrinsicPath ((r-a)/(R-a)) (f θ) (g θ) =
      dlsAnnulusData 0 a f g (0 + r • θ.val) := by
    simp only [dlsAnnulusData,dls_dist_polar _ hr.le θ,dls_direction_polar _ hr θ]
    rcases he with rfl|rfl
    · rw [sub_self,zero_div,dlsIntrinsicPath_start le_rfl,ite_eq_left rfl]
    rw [div_self (sub_pos.mpr hR).ne',dlsIntrinsicPath_end le_rfl,ite_eq_right hR.ne']
  rw [← hh]
  exact ht

theorem dlsDoubleShellPath_trace (ha : 0 < a) (hsmall : 2*a < 1/2)
    (hf : MemSphereSobolev 2 f) (hg : MemSphereSobolev 2 g) (T : Z)
    (hu : MemMetricSobolev (dlsAnnulus (0:X) a 1 : Set X) 2 (dlsDoubleShellPath a f g T)) :
    HasSobolevTrace (dlsAnnulus (0:X) a 1) (dlsDoubleShellPath a f g T) (dlsAnnulusData 0 a f g) := by
  have hR : a < 1 := by linarith
  apply dls_annulus_trace_of_density ha hR hu
  intro r hr he
  have h : IsDLSShell (0:X) a 1 (dlsAnnulus (0:X) a 1) := IsDLSShell.annulus _ ha.le hR
  filter_upwards [h.radial_density hr he hf,h.radial_density hr he hg] with θ h₁ h₂
  have hd := radial_tendsto hr θ (dlsAnnulus (0:X) a 1)
  have hinner := dlsIntrinsicPath_tendsto ((hd.sub_const a).div_const (2*a-a)) h₁
    (tendsto_const_nhds (x:=T))
  have ht := dlsIntrinsicPath_tendsto ((hd.sub_const (1/2)).div_const (1-1/2)) hinner h₂
  have hh : dlsIntrinsicPath ((r-1/2)/(1-1/2))
      (dlsIntrinsicPath ((r-a)/(2*a-a)) (f θ) T) (g θ) =
      dlsAnnulusData 0 a f g (0 + r • θ.val) := by
    simp only [dlsAnnulusData,dls_dist_polar _ hr.le θ,dls_direction_polar _ hr θ]
    rcases he with rfl|rfl
    · rw [sub_self,zero_div,dlsIntrinsicPath_start le_rfl,
        dlsIntrinsicPath_start (by norm_num; linarith),ite_eq_left rfl]
    rw [dlsIntrinsicPath_end (by norm_num),ite_eq_right hR.ne']
  rw [← hh]
  exact ht

end LeanGeometry.QValued
