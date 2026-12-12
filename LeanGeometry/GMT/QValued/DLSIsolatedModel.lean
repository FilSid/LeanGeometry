module

public import LeanGeometry.GMT.QValued.DLSIsolatedSupport
public import LeanGeometry.GMT.QValued.DLSCylindricalBlowup

/-! # Uniform separation of continuous models and positive target rescaling -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {n P Q : ℕ} {Ω : Opens (Source 2)} {f g : Source 2 → Sym (Source n) Q}
local notation "μΩ" => volume.restrict (Ω : Set (Source 2))

variable {x y : Source 2} {r R α : ℝ}
local notation "X" => Source 2
variable {K L : ℕ} {A B' : Sym (Source n) Q}
local notation "Y" => Source n
local notation "Z" => Sym Y Q
local notation "o" => Sym.replicate Q (0:Y)

local notation "𝔹" => ball (0:X) 1
local notation "𝒟" => dlsUnitBall X
local notation "𝔻" => ball (0:ℂ) 1
local notation "𝒰" => dlsUnitBall ℂ
local notation "μ" => volume.restrict 𝔻

local notation "𝔹c" => closedBall (0:X) 1
local notation "ν" => volume.restrict 𝔹
variable {ι : Type} [Fintype ι] {k : ι → ℕ}
local notation "𝔓" => (𝔹c \ {(0:X)})
variable {a A₀ : Source 2 → ∀ i, Sym (Source n) (k i)} {δ : Source 2 → ℝ}

theorem dls_uniform_cluster_gap {S : Set X} (hS : IsCompact S)
    (hc : ∀ i, ContinuousOn (fun x => A₀ x i) S)
    (hd : ∀ x ∈ S, ∀ i j, i ≠ j → ∀ v ∈ A₀ x i, ∀ w ∈ A₀ x j, v ≠ w) :
    ∃ ε > 0, ∀ x ∈ S, ∀ i j, i ≠ j → ∀ v ∈ A₀ x i, ∀ w ∈ A₀ x j, 8 * ε ≤ dist v w := by
  let gap (T : Set X) (ε : ℝ) := ∀ x ∈ T, ∀ i j, i ≠ j →
    ∀ v ∈ A₀ x i, ∀ w ∈ A₀ x j, 8 * ε ≤ dist v w
  refine hS.induction_on (p:=fun T => ∃ ε > 0, gap T ε) ⟨1,one_pos,by simp [gap]⟩ ?_ ?_ ?_
  · rintro _ _ h ⟨ε,hε,hg⟩
    exact ⟨ε,hε,fun x hx => hg x (h hx)⟩
  · rintro _ _ ⟨ε,hε,hg⟩ ⟨η,hη,hg'⟩
    refine ⟨min ε η,lt_min hε hη,?_⟩
    rintro x (hx|hx) i j hij v hv w hw
    · exact le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
        (hg x hx i j hij v hv w hw)
    · exact le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
        (hg' x hx i j hij v hv w hw)
  intro x hx
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i j, ∀ _ : i ≠ j, ∀ p q,
      10 * ε < dist (sheets (A₀ x i) p) (sheets (A₀ x j) q) := by
    simp only [Filter.eventually_all]
    intro i j hij p q
    have hp := hd _ hx i j hij _ ((sheets_range _ _).mpr ⟨p,rfl⟩)
      _ ((sheets_range _ _).mpr ⟨q,rfl⟩)
    have h : Tendsto (fun t : ℝ => 10 * t) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero,id_eq] using (tendsto_const_nhds (x:=(10:ℝ))).mul
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
    exact h.eventually (gt_mem_nhds (dist_pos.mpr hp))
  obtain ⟨ε,hh,hε⟩ := (he.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin)).exists
  have hε' : 0 < ε := hε
  let T := {z : X | ∀ i, dist (A₀ z i) (A₀ x i) < ε}
  have ht : T ∈ 𝓝[S] x := Filter.eventually_all.mpr fun i =>
    Metric.tendsto_nhds.mp (hc i x hx) ε hε'
  refine ⟨T,ht,ε,hε',?_⟩
  intro z hz i j hij v hv w hw
  obtain ⟨v',hv',hdv⟩ := dls_cluster_close hv (A₀ x i)
  obtain ⟨w',hw',hdw⟩ := dls_cluster_close hw (A₀ x j)
  obtain ⟨p,rfl⟩ := (sheets_range _ _).mp hv'
  obtain ⟨q,rfl⟩ := (sheets_range _ _).mp hw'
  rw [dist_comm] at hdv
  linarith [hh i j hij p q,hz i,hz j,
    dist_triangle4 (sheets (A₀ x i) p) v w (sheets (A₀ x j) q)]

private theorem dilate_continuous {c : X → ℝ} (hc : ContinuousOn c 𝔓) (hf : ContinuousOn f 𝔓) :
    ContinuousOn (fun z => dilate (c z) (f z)) 𝔓 := by
  intro x hx
  apply tendsto_iff_seq_tendsto.mpr
  intro a ha
  exact dls_tendsto_dilate ((hc x hx).tendsto.comp ha) ((hf x hx).tendsto.comp ha)

theorem dls_cluster_model_of_angular {G : X → Z} {c : X → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hc : ContinuousOn c 𝔓) (hp : ∀ x ∈ 𝔓, 0 < c x)
    (hf : ContinuousOn f 𝔹c) (hz : f 0 = o)
    (ha : ∀ i, ContinuousOn (fun x => A₀ x i) 𝔓)
    (he : ∀ x ∈ 𝔓, (G x).val = ∑ i, (A₀ x i).val)
    (hd : ∀ x ∈ 𝔓, ∀ i j, i ≠ j → ∀ v ∈ A₀ x i, ∀ w ∈ A₀ x j, 8 * ε ≤ dist v w)
    (hu : ∀ x ∈ 𝔓, dist (dilate (c x) (G x)) (f x) ≤ c x * ε) :
    DLSClusterModel f (fun x i => dilate (c x) (A₀ x i)) (fun x => c x * ε) := by
  refine ⟨hf,hz,hc.mul continuousOn_const,fun x hx => mul_pos (hp x hx) hε,
    fun i => dilate_continuous hc (ha i),?_,?_⟩
  · intro x hx i j hij v hv w hw
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp (show v ∈ (A₀ x i).val.map (c x • ·) from hv)
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp (show w ∈ (A₀ x j).val.map (c x • ·) from hw)
    rw [dist_smul₀,Real.norm_of_nonneg (hp x hx).le,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hd _ hx i j hij a ha b hb) (hp x hx).le
  intro x hx
  refine ⟨dilate (c x) (G x),?_,hu x hx⟩
  let M : Multiset Y →+ Multiset Y :=
    ⟨⟨Multiset.map (c x • ·),Multiset.map_zero _⟩,Multiset.map_add _⟩
  change M (G x).val = ∑ i, M (A₀ x i).val
  rw [he x hx,map_sum]

@[expose] def dlsDiskDirection (z : X) := ‖z‖⁻¹ • z

theorem dlsDiskDirection_mem (hx : x ∈ 𝔓) : dlsDiskDirection x ∈ sphere (0:X) 1 := by
  rw [mem_sphere,dist_zero_right,dlsDiskDirection,norm_smul,Real.norm_of_nonneg
    (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (show x ≠ 0 from hx.2))]

theorem dlsDiskDirection_continuous : ContinuousOn dlsDiskDirection 𝔓 :=
  (continuousOn_id.norm.inv₀ (fun y (hx : y ∈ 𝔓) => norm_ne_zero_iff.mpr hx.2)).smul continuousOn_id

theorem dlsDiskDirection_orbit (i : Fin P) (x : X) :
    dlsDiskDirection (dlsOrbitPoint i x) = dlsOrbitPoint i (dlsDiskDirection x) := by
  rw [dlsDiskDirection,dlsOrbitPoint_norm,dlsDiskDirection,dlsOrbitPoint,dlsOrbitPoint,
    map_smul,map_smul,map_smul]

theorem dlsDiskDirection_power (P : ℕ) (x : X) :
    dlsDiskDirection (dlsPowerPoint P x) = dlsPowerPoint P (dlsDiskDirection x) := by
  rw [dlsDiskDirection,dlsPowerPoint_norm,dlsDiskDirection,dlsPowerPoint,dlsPowerPoint,
    map_smul,Complex.real_smul,mul_pow,← Complex.ofReal_pow,← Complex.real_smul,
    map_smul,inv_pow]

theorem dlsPowerPoint_punctured (P : ℕ) (hx : x ∈ 𝔓) : dlsPowerPoint P x ∈ 𝔓 := by
  have he : ‖x‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hx.1
  have hn : x ≠ 0 := hx.2
  refine ⟨?_,?_⟩
  · rw [mem_closedBall,dist_zero_right,dlsPowerPoint_norm]
    exact pow_le_one₀ (norm_nonneg _) he
  change dlsPowerPoint P x ≠ 0
  rw [← norm_ne_zero_iff,dlsPowerPoint_norm]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr hn)

end LeanGeometry.QValued
