module

public import LeanGeometry.GMT.QValued.DLSIsolatedZoom

/-! # Local constancy transferred from the two types of tangent maps -/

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
local notation "𝕊" => sphere (0:X) 1
local notation "𝕊₂" => sphere (0:X) (1/2)
variable {c : Source 2 → ℝ} {ε : ℝ}
variable (ht : ∀ ε > 0, ∃ (r : ℝ) (c : X → ℝ), 0 < r ∧
    DLSAngularApproximation (fun z => f (x + r • z)) g c ε)

private theorem continuous_replicate (K : ℕ) : Continuous (fun y : Y => Sym.replicate K y) := by
  let F (y : Y) := WithLp.toLp 2 (fun _ : Fin K => y)
  have hc : Continuous F := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ => continuous_id)
  have he : (fun y : Y => Sym.replicate K y) = forgetLabels ∘ F := by
    funext y
    symm
    apply Sym.eq_replicate.mpr
    intro v hv
    change v ∈ (List.ofFn (fun _ : Fin K => y) : Multiset Y) at hv
    simpa using (List.mem_ofFn.mp (Multiset.mem_coe.mp hv)).choose_spec.symm
  rw [he]
  exact forgetLabels_lipschitz.continuous.comp hc

include ht in
theorem dls_isolated_from_split (hK : 0 < K) (hL : 0 < L) (he : K + L = Q)
    {U : X → Sym Y K} {V : X → Sym Y L}
    (hU : ContinuousOn U 𝕊₂) (hV : ContinuousOn V 𝕊₂)
    (hadd : ∀ z ∈ 𝕊₂, (U z).val + (V z).val = (g z).val)
    (hd : ∀ z ∈ 𝕊₂, ∀ a ∈ U z, a ∉ V z) (ih : DLSLowerSupports Q n) :
    DLSFixedSupport f x := by
  let l : Bool → ℕ := fun b => if b then K else L
  let A (z : X) : ∀ b, Sym Y (l b)
    | true => U z
    | false => V z
  have hA (b : Bool) : ContinuousOn (fun z => A z b) 𝕊₂ := by
    cases b
    · exact hV
    · exact hU
  have hD (z : X) (hz : z ∈ 𝕊₂) : ∀ i j, i ≠ j → ∀ v ∈ A z i, ∀ w ∈ A z j, v ≠ w := by
    intro i j hij v hv w hw hvw
    subst w
    cases i <;> cases j
    · contradiction
    · exact hd z hz v hw hv
    · exact hd z hz v hv hw
    · contradiction
  obtain ⟨ε,hε,hgap⟩ := dls_uniform_cluster_gap (A₀:=A) (isCompact_sphere _ _) hA hD
  obtain ⟨r,c,hr,hc⟩ := ht ε hε
  let t (z : X) := (1/2:ℝ) • dlsDiskDirection z
  have hct : ContinuousOn t 𝔓 := (continuousOn_const (c:=(1/2:ℝ))).smul dlsDiskDirection_continuous
  have hct' : MapsTo t 𝔓 𝕊₂ := fun _ hz => dls_half_direction_mem hz
  have hsum (z : X) (hz : z ∈ 𝔓) : (g (t z)).val = ∑ i, (A (t z) i).val := by
    rw [Fintype.sum_bool]
    exact (hadd _ (hct' hz)).symm
  have hmodel := dls_cluster_model_of_angular (G:=g ∘ t) (A₀:=A ∘ t)
    hε hc.scale hc.positive hc.continuous hc.zero (fun i => (hA i).comp' hct hct')
    hsum (fun _ hz => hgap _ (hct' hz)) hc.close
  exact DLSFixedSupport.unzoom hr
    (hmodel.support_binary (l:=l) hK hL he hc.minimizing ih)

include ht in
theorem dls_isolated_from_cover [NeZero n] (hP : 1 < P) (hK : 0 < K) (he : P*K=Q)
    {A : X → Y} (hA : ContinuousOn A 𝕊)
    (hadd : ∀ z ∈ 𝕊, (g ((1/2:ℝ) • dlsPowerPoint P z)).val =
      ∑ i : Fin P, Multiset.replicate K (A (dlsOrbitPoint i z)))
    (hd : ∀ z ∈ 𝕊, Function.Injective (fun i : Fin P => A (dlsOrbitPoint i z)))
    (ih : DLSLowerSupports Q n) : DLSFixedSupport f x := by
  let : NeZero P := ⟨(Nat.zero_lt_of_lt hP).ne'⟩
  let : NeZero K := ⟨hK.ne'⟩
  let T (z : X) (i : Fin P) := Sym.replicate K (A (dlsOrbitPoint i z))
  have hT (i : Fin P) : ContinuousOn (fun y => T y i) 𝕊 := by
    apply (continuous_replicate K).comp_continuousOn
    apply hA.comp' (by unfold dlsOrbitPoint;fun_prop)
    intro y hy
    simpa only [mem_sphere,dist_zero_right,dlsOrbitPoint_norm] using hy
  have hD (z : X) (hz : z ∈ 𝕊) : ∀ i j, i ≠ j → ∀ v ∈ T z i, ∀ w ∈ T z j, v ≠ w := by
    intro i j hij v hv w hw heq
    have hv' := Sym.eq_replicate.mp (show T z i = Sym.replicate K _ from rfl) v hv
    have hw' := Sym.eq_replicate.mp (show T z j = Sym.replicate K _ from rfl) w hw
    exact hij (hd z hz (hv'.symm.trans (heq.trans hw')))
  obtain ⟨ε,hε,hgap⟩ := dls_uniform_cluster_gap (A₀:=T) (isCompact_sphere _ _) hT hD
  obtain ⟨r,c,hr,hc⟩ := ht ε hε
  let F (z : X) := f (x + r • z)
  let p := dlsPowerPoint P
  let G (z : X) := g ((1/2:ℝ) • p (dlsDiskDirection z))
  have hp : MapsTo p 𝔓 𝔓 := fun _ hz => dlsPowerPoint_punctured P hz
  have hp' : MapsTo p 𝔹c 𝔹c := by
    intro y hy
    rw [mem_closedBall,dist_zero_right] at hy
    rw [mem_closedBall,dist_zero_right,show p = dlsPowerPoint P from rfl,dlsPowerPoint_norm]
    exact pow_le_one₀ (norm_nonneg _) hy
  have hpc : Continuous p := by unfold p dlsPowerPoint; fun_prop
  have hz : (F ∘ p) 0 = o := by
    have hzero : p 0 = 0 := by
      rw [← norm_eq_zero,show p = dlsPowerPoint P from rfl,dlsPowerPoint_norm,norm_zero,
        zero_pow (NeZero.ne P)]
    rw [Function.comp_apply,hzero]
    exact hc.zero
  have hu (z : X) (hz : z ∈ 𝔓) :
      dist (dilate (c (p z)) (G z)) (F (p z)) ≤ c (p z) * ε := by
    have h := hc.close _ (hp hz)
    unfold p at h
    rwa [dlsDiskDirection_power] at h
  have hmodel := dls_cluster_model_of_angular (f:=F ∘ p) (G:=G)
    (A₀:=fun z => T (dlsDiskDirection z)) (c:=c ∘ p)
    hε (hc.scale.comp hpc.continuousOn hp) (fun _ hz => hc.positive _ (hp hz))
    (hc.continuous.comp hpc.continuousOn hp') hz
    (fun i => (hT i).comp' dlsDiskDirection_continuous (fun _ h => dlsDiskDirection_mem h))
    (fun _ h => hadd _ (dlsDiskDirection_mem h)) (fun _ h => hgap _ (dlsDiskDirection_mem h)) hu
  apply DLSFixedSupport.unzoom hr
  refine hmodel.support_cover (f:=F) hP he hc.minimizing hc.continuous ?_ ?_ ih
  · intro z _ i
    simp only [Function.comp_apply,p,dlsPowerPoint_orbit,dlsDiskDirection_orbit,T,
      dlsOrbitPoint_zero]
  intro z _ i
  simp only [Function.comp_apply,p,dlsPowerPoint_orbit]

end LeanGeometry.QValued
