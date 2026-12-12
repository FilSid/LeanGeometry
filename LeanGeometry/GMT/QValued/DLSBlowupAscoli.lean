module

public import LeanGeometry.GMT.QValued.DLSBlowupRatio
import LeanGeometry.GMT.QValued.DLSEmbedAscoli
import TauCeti.Topology.MetricSpace.Holder
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Local compactness with eventual Hölder estimates on expanding balls -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {U : Opens (Source m)} {x c y : Source m} {r k s R : ℝ}
local notation "X" => Source m
local notation "μU" => volume.restrict (U : Set (Source m))

variable {α β : ℝ}
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)

local notation "V" => (Opens.mk (ball x R) isOpen_ball)
local notation "𝓝₊" => 𝓝[>] (0:ℝ)

/-- Arzelà–Ascoli with estimates that need hold only eventually on each
ball. No global continuity or boundedness of the individual maps is needed. -/
theorem dls_eventual_holder_compact {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    {u : ℕ → X → Y} (P : Y) (hβ : 0 < β)
    (hu : ∀ R : ℝ, 0 < R → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ j in atTop,
      u j 0 = P ∧ ∀ x ∈ ball (0:X) R, ∀ y ∈ ball (0:X) R,
        dist (u j x) (u j y) ≤ K * dist x y ^ β) :
    ∃ (d : ℕ → ℕ) (g : X → Y), StrictMono d ∧ Continuous g ∧
      TendstoLocallyUniformly (u ∘ d) g atTop := by
  classical
  let U (i : ℕ) := ball (0:X) ((i:ℝ)+1)
  have hpos (i : ℕ) : 0 < (i:ℝ)+1 := by positivity
  choose K hK h using fun i : ℕ => hu _ (hpos i)
  choose N hN using fun i => eventually_atTop.mp (h i)
  let v (i k : ℕ) := u (max k (N i))
  have localSub (i : ℕ) (a : ℕ → ℕ) : ∃ (b : ℕ → ℕ) (g : X → Y),
      StrictMono b ∧ TendstoUniformlyOn (fun k => v i (a (b k))) g atTop (U i) ∧
      ContinuousOn g (U i) := by
    have h₀ (k : ℕ) := hN i (max (a k) (N i)) (le_max_right _ _)
    have hB (k : ℕ) (z) (hz : z ∈ U i) :
        dist (v i (a k) z) P ≤ K i * ((i:ℝ)+1) ^ β := by
      rw [← (h₀ k).1]
      exact ((h₀ k).2 _ hz _ (mem_ball_self (hpos _))).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (mem_ball.mp hz).le hβ.le) (hK i))
    obtain ⟨b,g,hb,hg,hh⟩ := dls_holder_compact (s := U i) (f := fun k => v i (a k))
      P isBounded_ball.isCompact_closure (hK i) hβ hB (fun k => (h₀ k).2)
    have hl : HolderOnWith ⟨K i,hK i⟩ ⟨β,hβ.le⟩ g (U i) := HolderOnWith.of_dist_le hh
    exact ⟨b,g,hb,hg,hl.continuousOn hβ⟩
  choose next G hn ht hc using localSub
  let row : ℕ → ℕ → ℕ := Nat.rec id (fun i a => a ∘ next i a)
  have hr (i : ℕ) : StrictMono (row i) := by
    induction i with
    | zero => exact strictMono_id
    | succ i ih => exact ih.comp (hn i (row i))
  let d (k : ℕ) := row k k
  have hd : StrictMono d := by
    apply strictMono_nat_of_lt_succ
    intro k
    exact (hr k) ((Nat.lt_succ_self k).trans_le (hn k (row k)).le_apply)
  have conv (i : ℕ) : TendstoUniformlyOn (u ∘ d) (G i (row i)) atTop (U i) := by
    apply TendstoUniformlyOn.congr (F := fun k => v i (d k))
    · apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      obtain ⟨M,hM⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (ht i (row i)) ε hε)
      have later (j : ℕ) (hj : i+1 ≤ j) : ∀ k ≥ M, ∀ z ∈ U i,
          dist (G i (row i) z) (v i (row j k) z) < ε := by
        induction j,hj using Nat.le_induction with
        | base => exact hM
        | succ j _ ih =>
          intro k hk
          exact ih _ (hk.trans (hn j (row j)).le_apply)
      filter_upwards [eventually_ge_atTop (i+1),eventually_ge_atTop M] with k hk hk'
      exact later k hk k hk'
    filter_upwards [hd.tendsto_atTop.eventually (eventually_ge_atTop (N i))] with k hk
    exact fun z _ => by simp only [v,max_eq_left hk,Function.comp_apply]
  let : Nonempty Y := ⟨P⟩
  let g (z : X) := limUnder atTop (fun k => u (d k) z)
  have hEq (i) : EqOn (G i (row i)) g (U i) :=
    fun _ hz => ((conv i).tendsto_at hz).limUnder_eq.symm
  refine ⟨d,g,hd,?_,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨i,hi⟩ := exists_nat_gt (dist z (0:X))
    have hz : z ∈ U i := mem_ball.mpr (hi.trans (lt_add_one _))
    exact ((hc i (row i)).congr (hEq i).symm).continuousAt (isOpen_ball.mem_nhds hz)
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro A hA
  obtain ⟨R,hR⟩ := hA.isBounded.subset_ball 0
  obtain ⟨i,hi⟩ := exists_nat_gt R
  exact ((conv i).congr_right (hEq i)).mono (hR.trans
    (ball_subset_ball (hi.trans (lt_add_one _)).le))


/-- A continuous representative obeys the quantitative interior estimate
from Theorem 3.9 at every pair of points. -/
theorem dlsBlowup_holder_estimate (m : ℕ) [NeZero m] (hβ : 0 < β)
    {s t : ℝ} (hst : s < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n Q : ℕ} {u : Source m → Sym (Source n) Q},
      MemMetricSobolev (ball (0 : Source m) t) 2 u →
      DLSRadialInequality ⟨ball (0 : Source m) t,isOpen_ball⟩ u β →
      ContinuousOn u (ball 0 t) →
      ∀ z ∈ ball (0 : Source m) s, ∀ w ∈ ball (0 : Source m) s,
        matchingDist (u z) (u w) ≤ C * Real.sqrt (dlsBallEnergy u 0 t) * dist z w ^ β := by
  obtain ⟨C,hC,h⟩ := dls_holder_of_radial_inequality m hβ hst
  refine ⟨C,hC,?_⟩
  intro n Q u hu hd hc
  obtain ⟨he,hh⟩ := h hu hd Subset.rfl
  have hl : HolderOnWith ⟨C * Real.sqrt (dlsBallEnergy u 0 t),by positivity⟩
      ⟨β,hβ.le⟩ (dlsEssentialRep u) (ball 0 s) := HolderOnWith.of_dist_le hh
  have eq := Measure.eqOn_open_of_ae_eq he isOpen_ball
    (hc.mono (ball_subset_ball hst.le)) (hl.continuousOn hβ)
  intro z hz w hw
  rw [eq hz,eq hw]
  exact hh _ hz _ hw

theorem dlsBlowup_eventually (hmin : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (hR : 0 < R) (hD : ∀ r ∈ Ioo 0 R, 0 < dlsBallEnergy f x r)
    (hs : 0 < s) :
    ∀ᶠ r in 𝓝₊, IsDirMinimizing ⟨ball (0:X) s,isOpen_ball⟩ (dlsBlowup f x r) ∧
      ContinuousOn (dlsBlowup f x r) (ball 0 s) := by
  filter_upwards [Ioo_mem_nhdsGT hR,(dls_tendsto_mul_zero_pos hs).eventually
    (Ioo_mem_nhdsGT hR)] with r hr ht
  exact ⟨dlsBlowup_minimizing hr.1 (hD r hr)
    (hmin.mono isBounded_ball (ball_subset_ball ht.2.le)),
    dlsBlowup_continuousOn hr.1 (hc.mono (ball_subset_ball ht.2.le))⟩

/-- Local uniform subsequential compactness for any positive scales tending to zero. -/
theorem dlsBlowup_compact [NeZero m] (hm : 2 ≤ m)
    (hmin : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (hR : 0 < R) (hz : f x = Sym.replicate Q 0)
    (hD : ∀ r ∈ Ioo 0 R, 0 < dlsBallEnergy f x r)
    (ha : 0 < α) (hi : Tendsto (dlsFrequency f x) 𝓝₊ (𝓝 α))
    (hβ : 0 < β) (hd : ∀ {s : ℝ} {g : X → Sym (Source n) Q},
      IsDirMinimizing ⟨ball (0:X) s,isOpen_ball⟩ g →
        DLSRadialInequality ⟨ball (0:X) s,isOpen_ball⟩ g β)
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop 𝓝₊) :
    ∃ (d : ℕ → ℕ) (g : X → Sym (Source n) Q), StrictMono d ∧ Continuous g ∧
      TendstoLocallyUniformly (fun j => dlsBlowup f x (ρ (d j))) g atTop := by
  let : ProperSpace (Sym (Source n) Q) := matching_properSpace
  apply dls_eventual_holder_compact (u := fun j => dlsBlowup f x (ρ j))
    (Sym.replicate Q 0) hβ
  intro s hs
  obtain ⟨C,hC,h⟩ := dlsBlowup_holder_estimate m hβ (lt_add_one s)
  let A := (s+1) ^ ((m:ℝ)-2+2*α)
  have ht : 0 < s+1 := by positivity
  have he := (dlsBlowup_energy_tendsto hm hmin hc hR hD ha hi ht).comp hρ
  refine ⟨C * Real.sqrt (A+1),by positivity,?_⟩
  filter_upwards [hρ.eventually (dlsBlowup_eventually hmin hc hR hD ht),
    he.eventually (gt_mem_nhds (lt_add_one A))] with j hj hj'
  refine ⟨dlsBlowup_center hz _,fun z hzs w hws => ?_⟩
  exact (h hj.1.sobolev (hd hj.1) hj.2 _ hzs _ hws).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hj'.le) hC)
      (Real.rpow_nonneg dist_nonneg _))

end LeanGeometry.QValued
