module

public import LeanGeometry.GMT.QValued.DLSMinCompactUpper
public import LeanGeometry.GMT.QValued.DLSFrequencyData

/-! # Compactness of Dirichlet minimizers

De Lellis–Spadaro, Proposition 3.20. The limit minimizes energy on every
relatively compact open subdomain and the energies there converge along
the original sequence. Neither a smooth boundary nor a sphere selection
hypothesis is imposed.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace Bornology
open scoped Topology ENNReal NNReal
attribute [local instance] matchingMetric

variable {m n Q : ℕ}
local notation "X" => Source m
local notation "Z" => Sym (Source n) Q
variable {Ω U : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
    {u : ℕ → Source m → Sym (Source n) Q}
    {b c : Fin m → Source m → ℝ} {A : Set (Source m)}
local notation "μΩ" => volume.restrict (Ω : Set X)
variable [NeZero n] [NeZero Q]

private theorem compact_bounded (hΩ : IsBounded (Ω : Set X))
    (h : DLSWeakConvergence Ω 2 u f) (hm : ∀ k, IsDirMinimizing Ω (u k))
    (hK : IsCompact (closure (U : Set X))) (hs : closure (U : Set X) ⊆ (Ω : Set X)) :
    IsDirMinimizing U f ∧ ∃ (d : ℕ → ℝ) (D : ℝ), HasDirichletEnergy U f D ∧
      (∀ k, HasDirichletEnergy U (u k) (d k)) ∧ Tendsto d atTop (𝓝 D) := by
  have hu := (subset_closure (s:=(U : Set X))).trans hs
  have hu' : U ≤ Ω := SetLike.coe_subset_coe.mp hu
  have hbU := hΩ.subset hu
  obtain ⟨b,hb⟩ := h.2.1.exists_least_bound Ω.isOpen hΩ
  obtain ⟨B,M,hB,hM⟩ := h.energy_bounds
  let D := dlsEnergyOn b U
  let d (k : ℕ) := dlsEnergyOn (B k) U
  have hD : HasDirichletEnergy U f D := hb.energy_subdomain hbU hu'
  have hd (k) : HasDirichletEnergy U (u k) (d k) := (hB k).energy_subdomain hbU hu'
  have ht : Tendsto d atTop (𝓝 D) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [h.energy_lower hΩ hB hM hb U.isOpen.measurableSet hu hε,
      h.energy_upper hΩ hm hB hM hK hs hb (fun _ _ => rfl) hε] with k hlo hup
    rw [Real.dist_eq,abs_lt]
    dsimp [D,d]
    constructor <;> linarith
  refine ⟨⟨D,hD,?_⟩,d,D,hD,hd,ht⟩
  intro g e hg htr
  obtain ⟨_,c,hc,rfl⟩ := hg
  have hp := hb.paste_bounded hbU hu' hc htr
  have he : dlsEnergyOn (fun j => dlsPaste U (b j) (c j)) U = dlsEnergyOn c U := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    simp only [dlsPaste_of_mem hx]
  change D ≤ dlsEnergyOn c U
  by_contra! hn
  obtain ⟨ε,hε,hε'⟩ := exists_between hn
  have hsmall := h.energy_upper hΩ hm hB hM hK hs hp
    (fun _ hx => dlsPaste_of_notMem hx _ _) (sub_pos.mpr hε)
  obtain ⟨k,hk,hk'⟩ := (hsmall.and (ht.eventually (lt_mem_nhds hε'))).exists
  rw [he,add_sub_cancel] at hk
  exact (not_lt_of_ge hk.le) hk'

/-- DLS Proposition 3.20, on an arbitrary open domain. -/
theorem dls_proposition_3_20 (h : DLSWeakConvergence Ω 2 u f)
    (hm : ∀ k, IsDirMinimizing Ω (u k))
    (hK : IsCompact (closure (U : Set X))) (hs : closure (U : Set X) ⊆ (Ω : Set X)) :
    IsDirMinimizing U f ∧ ∃ (d : ℕ → ℝ) (D : ℝ), HasDirichletEnergy U f D ∧
      (∀ k, HasDirichletEnergy U (u k) (d k)) ∧ Tendsto d atTop (𝓝 D) := by
  obtain ⟨R,hR⟩ := hK.isBounded.subset_ball 0
  let V : Opens X := Ω ⊓ ⟨ball 0 R,isOpen_ball⟩
  have hv : V ≤ Ω := inf_le_left
  have hb : IsBounded (V : Set X) := isBounded_ball.subset inter_subset_right
  exact compact_bounded hb (h.mono_bounded hb hv)
    (fun k => (hm k).mono_bounded hb hv) hK (subset_inter hs hR)

/-- Ball version of Proposition 3.20 expressed with the frequency function's
canonical energy. -/
theorem DLSWeakConvergence.minimizing_ball_energy (h : DLSWeakConvergence Ω 2 u f)
    (hm : ∀ k, IsDirMinimizing Ω (u k)) {x : X} {r : ℝ}
    (hs : closedBall x r ⊆ (Ω : Set X)) :
    IsDirMinimizing ⟨ball x r,isOpen_ball⟩ f ∧
      Tendsto (fun k => dlsBallEnergy (u k) x r) atTop (𝓝 (dlsBallEnergy f x r)) := by
  obtain ⟨hmin,d,D,hD,hd,ht⟩ := dls_proposition_3_20 (U:=⟨ball x r,isOpen_ball⟩)
    h hm isBounded_ball.isCompact_closure (closure_ball_subset_closedBall.trans hs)
  have he (k) : dlsBallEnergy (u k) x r = d k := (hd k).dlsBallEnergy_eq
  refine ⟨hmin,?_⟩
  simp_rw [he,hD.dlsBallEnergy_eq]
  exact ht

end LeanGeometry.QValued
