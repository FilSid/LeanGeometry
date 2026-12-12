module

public import LeanGeometry.GMT.QValued.DLSJoinTrace
public import LeanGeometry.GMT.QValued.DLSTheorem08
import LeanGeometry.GMT.QValued.DLSApproxDiffEnergy
import LeanGeometry.GMT.QValued.DLSApproxDiffSpeed
import LeanGeometry.GMT.QValued.DLSApproxDiffLocal
import LeanGeometry.GMT.QValued.LipschitzSobolev
import LeanGeometry.GMT.QValued.DLSIntervalSelection
import LeanGeometry.GMT.QValued.DLSLipschitz
import LeanGeometry.GMT.QValued.DLSFrequencyData

/-! # Splitting off Sobolev summands of a minimizer

The energy of a sum of two Sobolev maps counts both multiplicities even
on coincidence sets. Compare the metric speeds of the concatenated
first-order labels with the speeds of the unordered map.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace Bornology
open scoped Topology NNReal
attribute [local instance] matchingMetric

variable {m n Q K L : ℕ} {Ω : Opens (Source m)}
    {f : Source m → Sym (Source n) Q} {g : Source m → Sym (Source n) K}
    {h : Source m → Sym (Source n) L}
    {b c e : Fin m → Source m → ℝ}
local notation "X" => Source m
local notation "Y" => Source n
local notation "μΩ" => volume.restrict (Ω : Set X)

private theorem join_speed {x : X} {a : Fin K → Y} {b' : Fin L → Y}
    {F : Fin K → X →L[ℝ] Y} {G : Fin L → X →L[ℝ] Y}
    (hg : HasQFDerivAt g a F x) (hh : HasQFDerivAt h b' G x) (hc : K + L = Q)
    (v : X) :
    Tendsto (fun t : ℝ => dist (dlsJoin hc (g (x + t • v)) (h (x + t • v)))
      (dlsJoin hc (g x) (h x)) / |t|) (𝓝[≠] 0)
      (𝓝 (Real.sqrt ((∑ i, ‖F i v‖^2) + ∑ i, ‖G i v‖^2))) := by
  subst Q
  obtain ⟨_,u,hu,_,hd⟩ := hasQFDerivAt_iff_selection.mp hg
  obtain ⟨_,w,hw,_,hd'⟩ := hasQFDerivAt_iff_selection.mp hh
  have hv := metric_speed_of_selection
    (f:=fun t : ℝ => dlsJoin rfl (g (x + t • v)) (h (x + t • v)))
    (g:=fun t => Fin.append (u (x + t • v)) (w (x + t • v)))
    (v:=Fin.append (fun i => F i v) (fun i => G i v)) (x:=0)
    (by
      intro t
      rw [List.ofFn_fin_append,← Multiset.coe_add,dlsJoin_val]
      exact congrArg₂ (· + ·) (congrArg Subtype.val (hu _)) (congrArg Subtype.val (hw _)))
    (by
      intro i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simp only [Fin.append_left]
        exact (hd j).hasLineDerivAt v
      · intro j
        simp only [Fin.append_right]
        exact (hd' j).hasLineDerivAt v)
  simpa only [zero_smul,add_zero,sub_zero,Fin.sum_univ_add,Fin.append_left,
    Fin.append_right] using! hv

private theorem join_lip {A B : ℝ≥0} (hg : LipschitzWith A g)
    (hh : LipschitzWith B h) (hc : K + L = Q) :
    LipschitzWith (A+B) (fun x => dlsJoin hc (g x) (h x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_add,add_mul]
  refine le_trans ?_ (add_le_add (hg.dist_le_mul x y) (hh.dist_le_mul x y))
  refine le_of_sq_le_sq (le_trans
    (matchingDist_sq_le_add (dlsJoin_val hc (g x) (h x)).symm (dlsJoin_val hc (g y) (h y)).symm) ?_)
    (add_nonneg dist_nonneg dist_nonneg)
  change dist (g x) (g y)^2 + dist (h x) (h y)^2 ≤ _
  nlinarith only [mul_nonneg (dist_nonneg (x:=g x) (y:=g y)) (dist_nonneg (x:=h x) (y:=h y))]

private theorem lip_columns [NeZero Q] {A : ℝ≥0} (hΩ : IsBounded (Ω : Set X))
    (hf : IsLeastSobolevBound Ω 2 f b) {u : X → Sym Y Q} (hu : LipschitzWith A u) :
    ∀ᵐ x ∂μΩ, f x = u x → ∃ a F, HasQFDerivAt u a F x ∧
      ∀ j, b j x ^ 2 = ∑ i, ‖F i (EuclideanSpace.single j 1)‖^2 := by
  have hs := (memMetricSobolev_of_lipschitz _ Ω.isOpen hΩ
    (u:=u) (K:=A) hu.dist_le_mul 2 one_le_two).1
  obtain ⟨c,hc⟩ := hs.exists_least_bound Ω.isOpen hΩ
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
    ae_restrict_of_ae (ae_hasQFDerivAt_of_lipschitzOnWith Ω.isOpen hu.lipschitzOnWith),
    ae_all_iff.mpr (IsLeastSobolevBound.ae_eq_on_eq hΩ (hf.1.memMetric one_le_two) hs hf hc),
    dls_lipschitz_sheet_energy hΩ one_le_two hu hc] with x hx hd he h heq
  obtain ⟨a,F,hF⟩ := hd hx
  exact ⟨a,F,hF,fun j => by rw [he j heq]; exact h a F hF j⟩

private theorem join_columns [NeZero K] [NeZero L] (hΩ : IsBounded (Ω : Set X))
    (hc : K + L = Q) (hg : IsLeastSobolevBound Ω 2 g b) (hh : IsLeastSobolevBound Ω 2 h c)
    (hf : IsLeastSobolevBound Ω 2 (fun x => dlsJoin hc (g x) (h x)) e) :
    ∀ᵐ x ∂μΩ, ∀ j, e j x ^ 2 = (b j x)^2 + (c j x)^2 := by
  have hK := NeZero.pos K
  have : NeZero Q := ⟨by omega⟩
  apply (hg.1.memMetric one_le_two).ae_of_lipschitz_coincidences (Ω:=Ω)
  intro u A hu
  apply (hh.1.memMetric one_le_two).ae_of_lipschitz_coincidences (Ω:=Ω)
  intro v B hv
  filter_upwards [lip_columns hΩ hg hu,lip_columns hΩ hh hv,
    lip_columns hΩ hf (join_lip hu hv hc)] with x hu' hv' hw' he' he j
  obtain ⟨a,F,hF,heF⟩ := hu' he
  obtain ⟨d,G,hG,heG⟩ := hv' he'
  obtain ⟨k,H,hH,heH⟩ := hw' (congrArg₂ (dlsJoin hc) he he')
  have hcol := tendsto_nhds_unique (hH.metric_speed (EuclideanSpace.single j 1))
    (join_speed hF hG hc (EuclideanSpace.single j 1))
  rw [heH,heF,heG]
  exact (Real.sqrt_inj (by positivity) (by positivity)).mp hcol


/-- Exact additivity of energy for general Sobolev summands. -/
theorem HasDirichletEnergy.join [NeZero K] [NeZero L] {D E : ℝ}
    (hg : HasDirichletEnergy Ω g D) (hh : HasDirichletEnergy Ω h E)
    (hΩ : IsBounded (Ω : Set X)) (hc : K + L = Q) :
    HasDirichletEnergy Ω (fun x => dlsJoin hc (g x) (h x)) (D + E) := by
  obtain ⟨_,⟨hf,e,he,_⟩,_⟩ := hg.join_le hh hΩ hc
  obtain ⟨_,b,hb,rfl⟩ := hg
  obtain ⟨_,c,hc',rfl⟩ := hh
  refine ⟨hf,e,he,?_⟩
  have hi : Integrable (fun x => ∑ j, (b j x)^2) μΩ :=
    integrable_finsetSum _ fun j _ => (hb.1.1 j).1.integrable_sq
  have hj : Integrable (fun x => ∑ j, (c j x)^2) μΩ :=
    integrable_finsetSum _ fun j _ => (hc'.1.1 j).1.integrable_sq
  rw [← integral_add hi hj]
  apply integral_congr_ae
  filter_upwards [join_columns hΩ hc hb hc' he] with x hx
  simp only [hx,Finset.sum_add_distrib]

/-- A decomposition into two Sobolev maps of positive multiplicity
preserves Dirichlet minimality, including when the sheets touch. -/
theorem IsDirMinimizing.of_join [NeZero K] [NeZero L]
    {V : Opens (Source (m+1))} {u : Source (m+1) → Sym (Source n) K}
    {v : Source (m+1) → Sym (Source n) L} {hc : K + L = Q}
    (hm : IsDirMinimizing V (fun x => dlsJoin hc (u x) (v x)))
    (hV : IsDLSLipschitzDomain V) (hb : IsBounded (V : Set (Source (m+1))))
    (hu : MemMetricSobolev V 2 u) (hv : MemMetricSobolev V 2 v) :
    IsDirMinimizing V u ∧ IsDirMinimizing V v := by
  obtain ⟨D,hD,_⟩ := hu.existsUnique_dirichletEnergy V.isOpen hb
  obtain ⟨E,hE,_⟩ := hv.existsUnique_dirichletEnergy V.isOpen hb
  obtain ⟨a,ha,_⟩ := hV.trace_exists hb hu
  obtain ⟨b,hb',_⟩ := hV.trace_exists hb hv
  have hmin := (hV.minimizing_iff hb (hD.join hE hb hc)
    (ha.join hb' hV hb hu hv hc)).mp hm
  constructor
  · apply (hV.minimizing_iff hb hD ha).mpr
    intro w c W hw ht he
    have ht' := (ht.congr_boundary he).join hb' hV hb hw.1 hv hc
    exact le_of_add_le_add_right (hmin _ _ _ (hw.join hE hb hc) ht' EventuallyEq.rfl)
  · apply (hV.minimizing_iff hb hE hb').mpr
    intro w c W hw ht he
    have ht' := ha.join (ht.congr_boundary he) hV hb hu hw.1 hc
    exact le_of_add_le_add_left (hmin _ _ _ (hD.join hw hb hc) ht' EventuallyEq.rfl)

end LeanGeometry.QValued
