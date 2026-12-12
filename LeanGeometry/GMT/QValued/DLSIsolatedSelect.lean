module

public import LeanGeometry.GMT.QValued.DLSIsolatedBlocks

/-! # Continuous selection of clusters on the punctured disk -/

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

private theorem piece_le {s : ι → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (h : (∑ i, s i ^ 2) ≤ d ^ 2) (i : ι) : s i ≤ d :=
  le_of_sq_le_sq ((Finset.single_le_sum (f:=fun j => s j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans h) hd

/-- The comparison centers are continuous away from zero. The radius is
measured in the original target, so it may shrink to zero at the puncture. -/
structure DLSClusterModel (f : X → Z) (A : X → ∀ i, Sym Y (k i)) (δ : X → ℝ) : Prop where
  continuous : ContinuousOn f 𝔹c
  zero : f 0 = o
  radius : ContinuousOn δ 𝔓
  pos : ∀ x ∈ 𝔓, 0 < δ x
  centers : ∀ i, ContinuousOn (fun x => A x i) 𝔓
  apart : ∀ x ∈ 𝔓, ∀ i j, i ≠ j → ∀ v ∈ A x i, ∀ w ∈ A x j, 8 * δ x ≤ dist v w
  close : ∀ x ∈ 𝔓, ∃ T : Z, T.val = ∑ i, (A x i).val ∧ dist T (f x) ≤ δ x

structure DLSClusterSelection (f : X → Z) (A a : X → ∀ i, Sym Y (k i)) (δ : X → ℝ) :
    Prop where
  zero : ∀ i, a 0 i = Sym.replicate _ 0
  sum : ∀ x ∈ 𝔓, (f x).val = ∑ i, (a x i).val
  near : ∀ x ∈ 𝔓, ∀ i, dist (a x i) (A x i) ≤ δ x

theorem DLSClusterModel.select (h : DLSClusterModel f A₀ δ) :
    ∃ a, DLSClusterSelection f A₀ a δ := by
  classical
  have he (x : X) (hx : x ∈ 𝔓) : ∃ b : ∀ i, Sym Y (k i),
      (f x).val = ∑ i, (b i).val ∧ ∀ i, dist (b i) (A₀ x i) ≤ δ x := by
    obtain ⟨T,hT,hd⟩ := h.close x hx
    have ha (i j : ι) (hij : i ≠ j) (v : Y) (hv : v ∈ A₀ x i) (w : Y)
        (hw : w ∈ A₀ x j) : v ≠ w :=
      dist_pos.mp ((mul_pos (by norm_num) (h.pos x hx)).trans_le (h.apart x hx i j hij v hv w hw))
    obtain ⟨b,hb,hcost⟩ := dls_match_from_separated (f x) hT ha
    refine ⟨b,hb,fun i => ?_⟩
    rw [dist_comm]
    exact (piece_le dist_nonneg hcost i).trans hd
  choose b hb hd using he
  let a (x : X) (i : ι) := if hx : x ∈ 𝔓 then b x hx i else Sym.replicate _ 0
  refine ⟨a,fun i => by simp [a],?_,?_⟩
  · intro x hx
    simpa only [a,dite_eq_left hx] using hb x hx
  · intro x hx i
    simpa only [a,dite_eq_left hx] using hd x hx i

namespace DLSClusterSelection

theorem near_atom (ha : DLSClusterSelection f A₀ a δ) (hx : x ∈ 𝔓) (i : ι)
    {v : Y} (hv : v ∈ a x i) : ∃ w ∈ A₀ x i, dist v w ≤ δ x := by
  obtain ⟨w,hw,hvw⟩ := dls_cluster_close hv (A₀ x i)
  exact ⟨w,hw,hvw.trans (ha.near x hx i)⟩

theorem disjoint (ha : DLSClusterSelection f A₀ a δ) (h : DLSClusterModel f A₀ δ)
    (hx : x ∈ 𝔓) : ∀ i j, i ≠ j → ∀ v ∈ a x i, ∀ w ∈ a x j, v ≠ w := by
  intro i j hij v hv w hw he
  subst w
  obtain ⟨p,hp,hvp⟩ := ha.near_atom hx _ hv
  obtain ⟨q,hq,hvq⟩ := ha.near_atom hx _ hw
  rw [dist_comm] at hvp
  linarith [h.pos x hx,h.apart x hx i j hij p hp q hq,dist_triangle p v q]

theorem block_unique {a A₀ : X → ι → Sym Y K} (ha : DLSClusterSelection f A₀ a δ) (h : DLSClusterModel f A₀ δ)
    (hx : x ∈ 𝔓) (hy : y ∈ 𝔓) {i j : ι}
    (he : f x = f y) (hc : A₀ x i = A₀ y j) (hr : δ x = δ y) :
    a x i = a y j := by
  classical
  let p (v : Y) := ∃ w ∈ A₀ x i, dist v w ≤ δ x
  have filter (z : X) (hz : z ∈ 𝔓) (l : ι) (hc' : A₀ x i = A₀ z l) (hr' : δ x = δ z) :
      (f z).val.filter p = (a z l).val := by
    refine dls_block_filter (ha.sum z hz) l p ?_ ?_
    · intro v hv
      unfold p
      rw [hc',hr']
      exact ha.near_atom hz l hv
    intro m hm v hv hp
    unfold p at hp
    rw [hc',hr'] at hp
    obtain ⟨u,hu,hvu⟩ := hp
    obtain ⟨w,hw,hvw⟩ := ha.near_atom hz m hv
    rw [dist_comm] at hvw
    linarith [h.pos z hz,h.apart z hz m l hm w hw u hu,dist_triangle w v u]
  apply Subtype.ext
  rw [← filter x hx i rfl rfl,← filter y hy j hc hr,he]


theorem local_cost (ha : DLSClusterSelection f A₀ a δ) (h : DLSClusterModel f A₀ δ)
    (hx : x ∈ 𝔓) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W ∩ 𝔹c, ∀ z ∈ W ∩ 𝔹c,
      (∑ i, dist (a y i) (a z i) ^ 2) ≤ dist (f y) (f z) ^ 2 := by
  have hd := h.pos x hx
  have He : ∀ᶠ y in 𝓝[𝔓] x, dist (f y) (f x) < δ x ∧ δ y < 2 * δ x ∧
      ∀ i, dist (A₀ y i) (A₀ x i) < δ x := by
    exact (Metric.tendsto_nhds.mp ((h.continuous.mono sdiff_subset) x hx) _ hd).and
      (((h.radius x hx).eventually (gt_mem_nhds (show δ x < 2 * δ x by linarith))).and
      (Filter.eventually_all.mpr fun i => Metric.tendsto_nhds.mp (h.centers i x hx) _ hd))
  obtain ⟨U,hU,h'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp He
  obtain ⟨W,hW,hw,hxW⟩ := _root_.mem_nhds_iff.mp hU
  let T := W \ {(0:X)}
  have hp (y : X) (hy : y ∈ T ∩ 𝔹c) : y ∈ 𝔓 := ⟨hy.2,hy.1.2⟩
  have hs (y : X) (hy : y ∈ T ∩ 𝔹c) := h' ⟨hW hy.1.1,hp y hy⟩
  have near (y : X) (hy : y ∈ T ∩ 𝔹c) (i : ι) (v : Y) (hv : v ∈ a y i) :
      ∃ p ∈ A₀ x i, dist v p ≤ 3 * δ x := by
    obtain ⟨p,hp',hvp⟩ := dls_cluster_close hv (A₀ x i)
    refine ⟨p,hp',hvp.trans ?_⟩
    exact (dist_triangle _ (A₀ y i) _).trans (by
      linarith [ha.near y (hp y hy) i,(hs y hy).2.1,(hs y hy).2.2 i])
  refine ⟨T,hw.sdiff isClosed_singleton,⟨hxW,hx.2⟩,fun y hy z hz => ?_⟩
  refine dls_cluster_cost_of_separation (ha.sum y (hp y hy)) (ha.sum z (hp z hz))
    (ha.disjoint h (hp y hy)) (ha.disjoint h (hp z hz)) ?_
  intro i j hij v hv w hw'
  obtain ⟨p,hp',hvp⟩ := near y hy i v hv
  obtain ⟨q,hq',hwq⟩ := near z hz j w hw'
  rw [dist_comm] at hvp
  linarith [h.apart x hx i j hij p hp' q hq',dist_triangle4 p v w q,
    (hs y hy).1,(hs z hz).1,dist_triangle_right (f y) (f z) (f x)]

private theorem bound_zero (ha : DLSClusterSelection f A₀ a δ) (h : DLSClusterModel f A₀ δ)
    (hx : x ∈ 𝔹c) (i : ι) : dist (a x i) (a 0 i) ≤ dist (f x) (f 0) := by
  by_cases hz : x = 0
  · simp [hz]
  have hx' : x ∈ 𝔓 := ⟨hx,hz⟩
  obtain ⟨b,hb,hd⟩ := dls_match_from_separated (f 0) (ha.sum _ hx') (ha.disjoint h hx')
  have he : b i = Sym.replicate _ 0 := by
    apply Sym.eq_replicate.mpr
    intro v hv
    apply Sym.eq_replicate.mp h.zero
    change v ∈ (f 0).val
    rw [hb]
    exact Multiset.mem_sum.mpr ⟨i,Finset.mem_univ _,hv⟩
  rw [ha.zero,← he]
  exact piece_le dist_nonneg hd i

theorem continuous (ha : DLSClusterSelection f A₀ a δ) (h : DLSClusterModel f A₀ δ)
    (i : ι) : ContinuousOn (fun y => a y i) 𝔹c := by
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc := Metric.tendsto_nhds.mp (h.continuous _ hx) _ hε
  by_cases hz : x = 0
  · subst x
    filter_upwards [hc,self_mem_nhdsWithin] with y hy hy'
    exact (ha.bound_zero h hy' i).trans_lt hy
  obtain ⟨W,hW,hw,hd⟩ := ha.local_cost h (x:=x) ⟨hx,hz⟩
  filter_upwards [hc,mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hw),self_mem_nhdsWithin]
    with y hy hy' hy''
  exact (piece_le dist_nonneg (hd _ ⟨hy',hy''⟩ _ ⟨hw,hx⟩) i).trans_lt hy

theorem memMetric (ha : DLSClusterSelection f A₀ a δ) (h : DLSClusterModel f A₀ δ)
    (hf : MemMetricSobolev 𝔹 2 f) (i : ι) :
    MemMetricSobolev 𝔹 2 (fun y => a y i) := by
  refine dls_branch_memMetric hf (ha.continuous h i) ?_
  intro x hx hn
  obtain ⟨W,hW,hw,hd⟩ := ha.local_cost h (x:=x) ⟨hx,hn⟩
  refine ⟨W,hW,hw,fun y hy z hz => ?_⟩
  exact piece_le dist_nonneg (hd _ ⟨hy.1,ball_subset_closedBall hy.2⟩ _
    ⟨hz.1,ball_subset_closedBall hz.2⟩) i

end DLSClusterSelection

end LeanGeometry.QValued
