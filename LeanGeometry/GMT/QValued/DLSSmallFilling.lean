module

public import LeanGeometry.GMT.QValued.DLSCompressionEnergy
import LeanGeometry.GMT.QValued.DLSMetricTraceAll
import LeanGeometry.GMT.QValued.DLSTraceBall
import LeanGeometry.GMT.QValued.DLSComplexFilling

/-!
# Strict competitor estimate in DLS Proposition 3.10

A bound on the second moment around a multiple point in terms of the
boundary energy gives a gain uniform in the boundary data.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric

variable {d n Q : ℕ} {a R : ℝ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "Y" => Source n
local notation "Z" => Sym (Source n) Q
variable {x : Source (d+1)} {f g : sphere (0:Source (d+1)) 1 → Sym (Source n) Q}
local notation "𝔹" => ball (0:X) 1
variable {δ : ℝ}

private theorem compression_fixed (P : Y) (T : Z) :
    Continuous (fun x : X => T.map (fun v => P + dlsCompressionFactor δ x • (v-P))) := by
  let ψ (x : X) (v : Y) := P + dlsCompressionFactor δ x • (v-P)
  let F (b : Fin Q → Y) := forgetLabels (WithLp.toLp 2 b)
  have hc : Continuous F := forgetLabels_lipschitz.continuous.comp (PiLp.continuous_toLp 2 _)
  have he : (fun x => T.map (ψ x)) = F ∘ (fun x => fun i => ψ x (sheets T i)) := by
    funext x
    apply Subtype.ext
    change Multiset.map (ψ x) T.val = (List.ofFn (fun i => ψ x (sheets T i)) : Multiset Y)
    symm
    rw [← ofFn_sheets T,List.ofFn_comp',Multiset.map_coe]
  change Continuous (fun x => T.map (ψ x))
  rw [he]
  apply hc.comp
  unfold ψ dlsCompressionFactor
  fun_prop

private theorem compress_limit (P : Y) {T : Z} (hδ : δ ∈ Ioo (0:ℝ) 1)
    {l : Filter X} {x : X} (hx : ‖x‖ = 1) (hl : l ≤ 𝓝 x)
    {u : X → Z} (hu : Tendsto u l (𝓝 T)) : Tendsto (dlsCompress δ P u) l (𝓝 T) := by
  let v (y : X) (R : Z) := R.map (fun w => P + dlsCompressionFactor δ y • (w-P))
  have he : v x T = T := by
    simp [v,dlsCompressionFactor,hx]
  have hv : Tendsto (fun y => v y T) l (𝓝 (v x T)) :=
    (compression_fixed (δ:=δ) P T).continuousAt.tendsto.mono_left hl
  rw [he] at hv
  rw [tendsto_iff_dist_tendsto_zero] at hu hv ⊢
  have hhv := hu.add hv
  rw [add_zero] at hhv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhv
    (fun _ => dist_nonneg) ?_
  intro y
  have hh : LipschitzWith 1 (v y) := dls_lipschitz_sym_map (dls_compression_target_short hδ P y)
  exact (dist_triangle (v y (u y)) (v y T) T).trans
    (add_le_add (by simpa using hh.dist_le_mul (u y) T) le_rfl)

/-- Compression preserves the Sobolev trace of the homogeneous extension. -/
theorem dls_compression_trace (P : Y) (hδ : δ ∈ Ioo (0:ℝ) 1) (hg : MemSphereSobolev 2 g)
    (hu : MemMetricSobolev 𝔹 2 (dlsCompress δ P (g ∘ dlsDirection 0))) :
    HasSobolevTrace ⟨𝔹,isOpen_ball⟩ (dlsCompress δ P (g ∘ dlsDirection 0)) (g ∘ dlsDirection 0) := by
  rw [← hasSobolevTraceAt_two]
  apply (hasSobolevTraceAt_iff_density (IsDLSLipschitzDomain.ball (n := d) 0 1)
    isBounded_ball hu).mpr
  apply dls_ae_boundary_of_spheres 0 one_pos
  filter_upwards [(IsDLSShell.ball (0:X) one_pos).radial_density one_pos (Or.inr rfl) hg]
    with θ hθ
  rw [Function.comp_apply,dls_direction_polar _ one_pos θ]
  exact compress_limit P hδ (by simp) (dlsInteriorDensity_le_nhds ⟨𝔹,isOpen_ball⟩
    (0 + (1:ℝ) • θ.val)) hθ

private theorem compression_gain {a b M : ℝ} (hb : 0 < b) (ha : b < a) (hM : 0 ≤ M) :
    ∃ δ ∈ Ioo (0:ℝ) 1, 0 < (1-δ)*a + δ*b + 4*δ^2*b*M ∧
      (1-δ)*a + δ*b + 4*δ^2*b*M < a := by
  have hp : 0 < 4*b*M + 1 := by positivity
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min one_pos (div_pos (sub_pos.mpr ha) hp))
  obtain ⟨hu,hv⟩ := lt_min_iff.mp hδ'
  have ht := (lt_div_iff₀ hp).mp hv
  have h₁ := sub_pos.mpr hu
  have h₂ := hb.trans ha
  refine ⟨δ,⟨hδ,hu⟩,by positivity,?_⟩
  nlinarith only [mul_lt_mul_of_pos_left ht hδ,sq_nonneg δ]

/-- Small-diameter competitor in DLS Proposition 3.10. The input bound is
the integrated second moment needed after selection of a center. -/
theorem dls_small_filling_uniform (hd : 3 ≤ d+1) (Q : ℕ)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ C < 1 / (((d+1:ℕ):ℝ)-2) ∧
      ∀ (n : ℕ) (g : S → Sym (Source n) Q) (G : ℝ), HasSphereDirichletEnergy 1 g G →
      ∀ P : Source n, (∫ θ : S, matchingDist (g θ) (Sym.replicate Q P) ^ 2 ∂σ) ≤ M * G →
      ∃ (h : X → Sym (Source n) Q) (D : ℝ),
        HasDirichletEnergy 𝔹 h D ∧
        HasSobolevTrace ⟨𝔹,isOpen_ball⟩ h (g ∘ dlsDirection 0) ∧ D ≤ C * G := by
  let m := ((d+1:ℕ):ℝ)
  have hm : 2 < m := by unfold m; exact_mod_cast hd
  have hl : 1/m < 1/(m-2) := one_div_lt_one_div_of_lt (by linarith) (by linarith)
  obtain ⟨δ,hδ,hc,hc'⟩ := compression_gain (by unfold m; positivity) hl hM
  refine ⟨_,hc,hc',fun n g G hg P hP => ?_⟩
  obtain ⟨D,hD,he⟩ := hg.compression hd P hδ
  refine ⟨_,D,hD,dls_compression_trace P hδ hg.1 hD.1,he.trans ?_⟩
  rw [add_mul (_ + _) (4 * _ * _ * _),mul_assoc (4 * _ * _) M]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hP (by positivity))

theorem dls_small_filling (hd : 3 ≤ d+1) (Q n : ℕ)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ C < 1 / (((d+1:ℕ):ℝ)-2) ∧
      ∀ (g : S → Sym (Source n) Q) (G : ℝ), HasSphereDirichletEnergy 1 g G →
      ∀ P : Source n, (∫ θ : S, matchingDist (g θ) (Sym.replicate Q P) ^ 2 ∂σ) ≤ M * G →
      ∃ (h : X → Sym (Source n) Q) (D : ℝ),
        HasDirichletEnergy 𝔹 h D ∧
        HasSobolevTrace ⟨𝔹,isOpen_ball⟩ h (g ∘ dlsDirection 0) ∧ D ≤ C * G := by
  obtain ⟨C,hC,hC₁,h⟩ := dls_small_filling_uniform hd Q M hM
  exact ⟨C,hC,hC₁,h n⟩

end LeanGeometry.QValued
