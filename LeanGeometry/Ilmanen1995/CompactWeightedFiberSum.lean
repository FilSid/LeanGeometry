module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Smooth pushforward sums on regular material pieces

Compactness excludes additional nonzero weights near each fiber.
Branches may leave the compact set, where their weights vanish.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff ENNReal Topology

variable {M D : Type*} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup D]

omit [T2Space M] in
private theorem compact_fiber_finite {p : M → D} (hp : Continuous p)
    {K : Set M} (hK : IsCompact K)
    (hl : ∀ m ∈ K, ∃ e : OpenPartialHomeomorph M D, m ∈ e.source ∧ EqOn e p e.source)
    (y : D) : {m ∈ K | p m = y}.Finite := by
  have hc : IsCompact {m ∈ K | p m = y} := hK.inter_right (isClosed_eq hp continuous_const)
  apply hc.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro m hm
  obtain ⟨e,hx,he⟩ := hl m hm.1
  refine ⟨e.source,e.open_source,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hx,hm⟩)⟩
  intro u hu
  exact e.injOn hu.1 hx (by rw [he hu.1,he hx,hu.2.2,hm.2])

private theorem eventually_injective_branches {ι : Type*} [Finite ι]
    {b : ι → D → M} {y : D} {a : ι → M} (ha : Injective a)
    (hb : ∀ i, Tendsto (b i) (𝓝 y) (𝓝 (a i))) :
    ∀ᶠ z in 𝓝 y, Injective (fun i ↦ b i z) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases hij : i = j
  · exact Eventually.of_forall (fun _ _ ↦ hij)
  · have hn : ¬ ∃ᶠ z in 𝓝 y, b i z = b j z :=
      fun h ↦ hij (ha (tendsto_nhds_unique_of_frequently_eq (hb i) (hb j) h))
    exact (not_frequently.mp hn).mono fun _ h e ↦ (h e).elim

private theorem fiber_weight_eventually_sum {p : M → D} (hp : Continuous p)
    {K : Set M} (hK : IsCompact K) {w : M → ℝ} (hw : support w ⊆ K)
    (y : D) [Fintype {m ∈ K | p m = y}]
    (e : {m ∈ K | p m = y} → OpenPartialHomeomorph M D)
    (he : ∀ m, m.val ∈ (e m).source) (hp' : ∀ m, EqOn (e m) p (e m).source) :
    (fun z ↦ ∑' m : {m ∈ K | p m = z}, w m.val) =ᶠ[𝓝 y]
      (fun z ↦ ∑ m, w ((e m).symm z)) := by
  classical
  let F := {m ∈ K | p m = y}
  let U := ⋃ i, (e i).source
  have hy (i : F) : e i i.val = y := (hp' i (he i)).trans i.property.2
  have ht (i : F) : y ∈ (e i).target := hy i ▸ (e i).map_source (he i)
  have hcont (i : F) : Tendsto (e i).symm (𝓝 y) (𝓝 i.val) := by
    have hv := (e i).continuousAt_symm (ht i)
    have hv' : (e i).symm y = i.val := by rw [← hy i,(e i).left_inv (he i)]
    rwa [ContinuousAt,hv'] at hv
  have hclosed : IsClosed (p '' (K \ U)) :=
    ((hK.diff (isOpen_iUnion fun i ↦ (e i).open_source)).image hp).isClosed
  have hout : y ∈ (p '' (K \ U))ᶜ := by
    rintro ⟨m,hm,heq⟩
    exact hm.2 (mem_iUnion.mpr ⟨⟨m,hm.1,heq⟩,he _⟩)
  have ha : ∀ᶠ z in 𝓝 y, ∀ i : F, z ∈ (e i).target :=
    eventually_all.mpr fun i ↦ (e i).open_target.eventually_mem (ht i)
  filter_upwards [hclosed.isOpen_compl.eventually_mem hout,ha,
    eventually_injective_branches Subtype.val_injective hcont] with z hz htz hinj
  let b (i : F) := (e i).symm z
  rw [tsum_subtype,tsum_eq_sum (s := Finset.univ.image b),Finset.sum_image hinj.injOn]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hb : p (b i) = z := (hp' i ((e i).map_target (htz i))).symm.trans
      ((e i).right_inv (htz i))
    by_cases hi : b i ∈ K
    · exact indicator_of_mem (show b i ∈ {m ∈ K | p m = z} from ⟨hi,hb⟩) _
    · rw [indicator_of_notMem (show b i ∉ {m ∈ K | p m = z} from fun h ↦ hi h.1)]
      exact (notMem_support.mp (mt (fun h ↦ hw h) hi)).symm
  · intro m hm
    apply indicator_of_notMem
    intro h
    have hu : m ∈ U := by
      by_contra hn
      exact hz ⟨m,⟨h.1,hn⟩,h.2⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hu
    exact hm (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by
      change (e i).symm z = m
      rw [← show e i m = z from (hp' i hi).trans h.2,(e i).left_inv hi]⟩)

/-- Sum a weight along a projection with local inverse branches on a
compact set containing its support. In particular no covering or
boundary regularity of the projected set is required. -/
public theorem contDiff_weighted_fiber_sum_of_compact [NormedSpace ℝ D]
    {p : M → D} (hp : Continuous p)
    {K : Set M} (hK : IsCompact K) {w : M → ℝ} (hw : support w ⊆ K)
    (g : M → ℝ≥0∞)
    (hl : ∀ m ∈ K, ∃ e : OpenPartialHomeomorph M D, m ∈ e.source ∧ EqOn e p e.source ∧
      ContDiffAt ℝ 1 (w ∘ e.symm) (p m) ∧
      ENNReal.ofReal ‖fderiv ℝ (w ∘ e.symm) (p m)‖ ≤ g m) :
    let f (y : D) := ∑' m : {m ∈ K | p m = y}, w m.val
    (∀ y, {m ∈ K | p m = y}.Finite) ∧ ContDiff ℝ 1 f ∧
      ∀ y, ENNReal.ofReal ‖fderiv ℝ f y‖ ≤ ∑' m : {m ∈ K | p m = y}, g m.val := by
  classical
  intro f
  have hf := compact_fiber_finite hp hK (fun m hm ↦ by
    obtain ⟨e,he,hp',_⟩ := hl m hm
    exact ⟨e,he,hp'⟩)
  suffices h : ∀ y, ContDiffAt ℝ 1 f y ∧
      ENNReal.ofReal ‖fderiv ℝ f y‖ ≤ ∑' m : {m ∈ K | p m = y}, g m.val from
    ⟨hf,contDiff_iff_contDiffAt.mpr (fun y ↦ (h y).1),fun y ↦ (h y).2⟩
  intro y
  let F := {m ∈ K | p m = y}
  let : Fintype F := (hf y).fintype
  choose e he hp' hc hd using fun m : F ↦ hl m.val m.property.1
  let a (i : F) := w ∘ (e i).symm
  have hloc : f =ᶠ[𝓝 y] fun z ↦ ∑ i, a i z :=
    fiber_weight_eventually_sum hp hK hw y e he hp'
  have hreg (m : F) : ContDiffAt ℝ 1 (a m) y := m.property.2 ▸ hc m
  refine ⟨(ContDiffAt.sum (f := a) (fun i _ ↦ hreg i)).congr_of_eventuallyEq hloc,?_⟩
  rw [hloc.fderiv_eq,fderiv_fun_sum (A := a) (fun i _ ↦ (hreg i).differentiableAt one_ne_zero),
    tsum_fintype]
  refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ norm_nonneg _)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := hd i
  rw [i.property.2] at hi
  exact hi

end LeanGeometry.Ilmanen1995
