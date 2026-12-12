module

public import LeanGeometry.GMT.QValued.DLSCircleParametrization
public import LeanGeometry.GMT.QValued.DLSSupport

/-! # De Lellis–Spadaro, Proposition 1.5

The circle is parametrized by the closed angular interval [0,2π] with
the endpoints identified. Its Q-th root covering is written explicitly
as in equation (1.5). The preimages are counted with multiplicity. For
an irreducible Sobolev loop they are all distinct, and evaluation at
angle zero parametrizes the set of lifts by the Q points of the fiber.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Topology
open scoped ENNReal
attribute [local instance] matchingMetric

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))

variable {E : Type*} [NormedAddCommGroup E] {Q : ℕ} {p : ℝ≥0∞}

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : ℝ → Sym E Q} {h k : ℝ → E}

/-- The single-valued Sobolev parametrizations in DLS Proposition 1.5(ii).
We use the unique continuous representative on the cut and extend by
zero off the parameter interval, so that equality counts circle maps. -/
@[expose] def IsCircleCover (p : ℝ≥0∞) (f : ℝ → Sym E Q) (h : ℝ → E) : Prop :=
  1 ≤ p ∧ h 𝓛 = h 0 ∧ (∀ x ∉ 𝓘, h x = 0) ∧
    AbsolutelyContinuousOnInterval h 0 𝓛 ∧ MemLp h p (volume.restrict 𝓘) ∧
    MemLp (deriv h) p (volume.restrict 𝓘) ∧
    ∀ t ∈ 𝓘, (List.ofFn (fun i : Fin Q => h (dlsRootAngle i t)) : Multiset E) = (f t).val

omit [FiniteDimensional ℝ E] in
theorem IsCircleCover.sheet_continuous (hh : IsCircleCover p f h) (i : Fin Q) :
    ContinuousOn (fun t => h (dlsRootAngle i t)) 𝓘 := by
  have hhc := hh.2.2.2.1.continuousOn
  rw [uIcc_of_le (by positivity : 0 ≤ 𝓛)] at hhc
  have ha : Continuous (dlsRootAngle i) := by unfold dlsRootAngle; fun_prop
  exact hhc.comp ha.continuousOn (fun _ hx => dlsRootAngle_mem i hx)

omit [FiniteDimensional ℝ E] in
theorem IsCircleCover.initial_mem (hh : IsCircleCover p f h) (hQ : 0 < Q) :
    h 0 ∈ (f 0).val := by
  rw [← hh.2.2.2.2.2.2 0 (left_mem_Icc.mpr (by positivity)),Multiset.mem_coe,List.mem_ofFn]
  exact ⟨⟨0,hQ⟩,by simp [dlsRootAngle]⟩

/-- Any possible initial value yields a parametrization, including when
p = 1 or p = ∞. -/
theorem IsCircleIrreducible.cover_start (hf : IsCircleIrreducible p f)
    {z : E} (hz : z ∈ (f 0).val) :
    ∃ h, IsCircleCover p f h ∧ h 0 = z := by
  have hL : 0 ≤ 𝓛 := by positivity
  obtain ⟨u,hu,hc,hz'⟩ := hf.cyclic hz
  obtain ⟨h,he,hoff,hp⟩ := hc.descend hf.1
  obtain ⟨ha,hd⟩ := hu.parametrization hf.1 hf.2.1.1 hp
  have hct : ContinuousOn h 𝓘 := uIcc_of_le hL ▸ ha.continuousOn
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hct.norm
  refine ⟨h,⟨hf.2.1.1,he,hoff,ha,MemLp.of_bound
    (hct.aestronglyMeasurable measurableSet_Icc) C ?_,hd,?_⟩,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hC (mem_image_of_mem _ hx)
  · intro t ht
    rw [show (fun i : Fin Q => h (dlsRootAngle i t)) = u t from funext (fun i => hp i t ht)]
    exact hu.1 _ ht
  · let i : Fin Q := ⟨0,hf.1⟩
    have h₀ := (hp i 0 (left_mem_Icc.mpr hL)).trans (hz' i rfl)
    simpa [dlsRootAngle,i] using h₀

omit [FiniteDimensional ℝ E] in
/-- The starting value determines a lift uniquely when all fibers
are simple. No differentiability is used in the continuation step. -/
theorem IsCircleCover.eq_of_initial_eq (hh : IsCircleCover p f h)
    (hk : IsCircleCover p f k) (hQ : 0 < Q) (hn : ∀ t ∈ 𝓘, (f t).val.Nodup)
    (he : h 0 = k 0) : h = k := by
  let u (t : ℝ) (i : Fin Q) := h (dlsRootAngle i t)
  let v (t : ℝ) (i : Fin Q) := k (dlsRootAngle i t)
  have hu : ∀ t ∈ 𝓘, (List.ofFn (u t) : Multiset E) = (f t).val := hh.2.2.2.2.2.2
  have hv : ∀ t ∈ 𝓘, (List.ofFn (v t) : Multiset E) = (f t).val := hk.2.2.2.2.2.2
  have hin (t) (ht : t ∈ 𝓘) : Function.Injective (u t) := by
    simpa only [← hu t ht,Multiset.coe_nodup,List.nodup_ofFn] using hn t ht
  have hm (j : Fin Q) (t) (ht : t ∈ 𝓘) : ∃ i, u t i = v t j := by
    rw [← List.mem_ofFn,← Multiset.mem_coe,hu t ht,← hv t ht,Multiset.mem_coe,List.mem_ofFn]
    exact ⟨j,rfl⟩
  have hcyc : IsCyclicSelection u := isCyclicSelection_root hh.2.1
  have kcyc : IsCyclicSelection v := isCyclicSelection_root hk.2.1
  have heq (j : Fin Q) : ∀ t ∈ 𝓘, u t j = v t j := by
    obtain ⟨j,hj⟩ := j
    induction j with
    | zero =>
      apply dls_circle_continuation hin hh.sheet_continuous (hk.sheet_continuous _) (hm _)
      simpa [u,v,dlsRootAngle] using he
    | succ j ih =>
      have hlt : j < Q := by omega
      apply dls_circle_continuation hin hh.sheet_continuous (hk.sheet_continuous _) (hm _)
      change u 0 ⟨j+1,hj⟩ = v 0 ⟨j+1,hj⟩
      rw [← hcyc ⟨j,hlt⟩ ⟨j+1,hj⟩ (.inl rfl),← kcyc ⟨j,hlt⟩ ⟨j+1,hj⟩ (.inl rfl)]
      exact ih hlt 𝓛 (right_mem_Icc.mpr (by positivity))
  funext t
  by_cases ht : t ∈ 𝓘
  · obtain ⟨i,x,hx,rfl⟩ := exists_dlsRootAngle hQ ht
    exact heq i x hx
  · exact (hh.2.2.1 t ht).trans (hk.2.2.1 t ht).symm

/-- The characterization (i)–(ii) of DLS Proposition 1.5. Nodup of the
Q-point multiset means precisely that its support has Q elements. -/
theorem dls_circle_irreducible_iff (hQ : 0 < Q) (hf : IsCircleSobolev p f) :
    IsCircleIrreducible p f ↔ (∀ t ∈ 𝓘, (f t).val.Nodup) ∧
      ∃ h : ℝ → E, IsCircleCover p f h := by
  constructor
  · intro hir
    obtain ⟨z,hz⟩ := Multiset.card_pos_iff_exists_mem.mp
      (show 0 < (f 0).val.card by rw [(f 0).property]; exact hQ)
    obtain ⟨h,hh,_⟩ := hir.cover_start hz
    exact ⟨hir.nodup,h,hh⟩
  · rintro ⟨hn,h,hh⟩
    exact dls_irreducible_of_cyclic (u := fun t i => h (dlsRootAngle i t)) hQ hf
      hh.2.2.2.2.2.2 hh.sheet_continuous (isCyclicSelection_root hh.2.1) hn

/-- DLS Proposition 1.5, final assertion. Exactly Q distinct Sobolev
single-valued maps satisfy equation (1.5). -/
theorem IsCircleIrreducible.card_cover (hf : IsCircleIrreducible p f) :
    Nat.card {h : ℝ → E // IsCircleCover p f h} = Q := by
  have h0 : (0:ℝ) ∈ 𝓘 := left_mem_Icc.mpr (by positivity)
  obtain ⟨u,hu⟩ := hf.2.1.selection
  have hm (i) : u 0 i ∈ (f 0).val := by
    rw [← hu.1 0 h0,Multiset.mem_coe,List.mem_ofFn]
    exact ⟨i,rfl⟩
  choose g hg he using fun i => hf.cover_start (hm i)
  let φ (i : Fin Q) : {h : ℝ → E // IsCircleCover p f h} := ⟨g i,hg i⟩
  have hb : Function.Bijective φ := by
    constructor
    · intro i j hij
      have hv : g i 0 = g j 0 := congrArg (fun h => h.val 0) hij
      rw [he i,he j] at hv
      exact hf.injective hu h0 hv
    · rintro ⟨h,hh⟩
      have hmem := hh.initial_mem hf.1
      rw [← hu.1 0 h0,Multiset.mem_coe,List.mem_ofFn] at hmem
      obtain ⟨i,hi⟩ := hmem
      exact ⟨i,Subtype.ext ((hg i).eq_of_initial_eq hh hf.1 hf.nodup ((he i).trans hi))⟩
  exact (Nat.card_eq_of_bijective φ hb).symm.trans (Nat.card_fin Q)

/-- DLS Proposition 1.5, arXiv:0803.0060v4, p. 9. The decomposition,
full support and covering criterion, and exact count of parametrizations
are simultaneous conclusions for the original loop. -/
theorem dls_proposition_1_5 (hQ : 0 < Q) (hf : IsCircleSobolev p f) :
    (∃ l : List (CirclePiece E), l ≠ [] ∧ (∀ g ∈ l, IsCircleIrreducible p g.2) ∧
      (l.map Sigma.fst).sum = Q ∧
      ∀ x ∈ 𝓘, (l.map fun g => (g.2 x).val).sum = (f x).val) ∧
    (IsCircleIrreducible p f ↔ (∀ t ∈ 𝓘, dlsSupportCard (f t) = Q) ∧
      ∃ h, IsCircleCover p f h) ∧
    (IsCircleIrreducible p f → Nat.card {h : ℝ → E // IsCircleCover p f h} = Q) := by
  classical
  have hs (t) : dlsSupportCard (f t) = Q ↔ (f t).val.Nodup := by
    rw [dlsSupportCard,← Multiset.toFinset_card_eq_card_iff_nodup,(f t).property]
  refine ⟨dls_circle_decomposition hQ hf,?_,fun hi => hi.card_cover⟩
  simpa only [hs] using dls_circle_irreducible_iff hQ hf

end LeanGeometry.QValued
