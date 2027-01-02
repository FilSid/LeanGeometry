module

public import LeanGeometry.Ilmanen1995.AtlasMaterialCoverage
import all LeanGeometry.Ilmanen1995.AtlasMaterialCoverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A common finite chart cover for compact regular windows

Ilmanen (1995), §4, Theorem 1, pp. 23–25. The limit immersion and the
material surfaces have unique chart labels on the same closed balls.
Inner balls cover the compact window on one tail of the original diagonal.
The label is constant on any connected piece contained in such a ball.
-/

namespace LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData

open Filter Function Set MeasureTheory Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

/-- An open cover with unique labels on a connected set has only one
label on that set. Overlaps outside the set are unrestricted. -/
private theorem unique_label_of_connected {X J : Type*} [TopologicalSpace X]
    {T : Set X} (hT : IsConnected T) (A U : J → Set X) (hu : ∀ j, IsOpen (U j))
    (he : ∀ x ∈ T, ∀ j, x ∈ U j ↔ x ∈ A j)
    (hp : ∀ x ∈ T, ∃! j, x ∈ A j) : ∃! j, T ⊆ A j := by
  obtain ⟨x, hx⟩ := hT.1
  obtain ⟨i, hi, hi'⟩ := hp x hx
  refine ⟨i, ?_, fun j hj ↦ hi' j (hj hx)⟩
  let V := ⋃ j, ⋃ (_ : j ≠ i), U j
  have hV : IsOpen V := isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hu j
  have hcov : T ⊆ U i ∪ V := by
    intro y hy
    obtain ⟨j, hj, _⟩ := hp y hy
    have hyU := (he y hy j).mpr hj
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hyU)
    exact Or.inr (mem_iUnion₂.mpr ⟨j, hji, hyU⟩)
  intro y hy
  by_contra hn
  have hyV := (hcov hy).resolve_left (mt (he y hy i).mp hn)
  obtain ⟨w, hw, hwi, hwV⟩ := hT.2 _ _ (hu i) hV hcov
    ⟨x, hx, (he x hx i).mpr hi⟩ ⟨y, hy, hyV⟩
  obtain ⟨j, hji, hwj⟩ := mem_iUnion₂.mp hwV
  exact hji ((hp w hw).unique ((he w hw j).mp hwj) ((he w hw i).mp hwi))

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)

/-- The chart labels over an ambient closed ball are indexed by the
actual immersion fiber of its center. -/
public structure FiberWindow where
  center : E
  regular : center ∈ (ν (-1)).support \ Q
  radius : ℝ
  radius_pos : 0 < radius
  avoids : Metric.closedBall center radius ⊆ Qᶜ
  label : ↥(D.atlas.immersion ⁻¹' {center}) → D.atlas.ι
  represents : ∀ q, q.val ∈ range (D.atlas.ιMap (label q))
  inside : ∀ q, Metric.closedBall center radius ⊆ D.atlas.U (label q)
  unique : ∀ y, D.atlas.immersion y ∈ Metric.closedBall center radius →
    ∃! q, y ∈ range (D.atlas.ιMap (label q))
  connected : ∀ T : Set D.atlas.manifold, IsConnected T →
    MapsTo D.atlas.immersion T (Metric.closedBall center radius) →
      ∃! q, T ⊆ range (D.atlas.ιMap (label q))

variable {D} in
/-- On the material surface at index k the same labels describe the
whole preimage of this closed ball, including connected pieces at its edge. -/
public structure FiberWindow.MaterialAt (w : D.FiberWindow) (k : ℕ) : Prop where
  hit : ∀ q, (D.compSet (w.label q) k ∩
    (S (D.diag k)).position ⁻¹' Metric.ball w.center (w.radius / 4)).Nonempty
  unique : ∀ x, (S (D.diag k)).position x ∈ Metric.closedBall w.center w.radius →
    ∃! q, x ∈ D.compSet (w.label q) k
  connected : ∀ T : Set M, IsConnected T →
    MapsTo (S (D.diag k)).position T (Metric.closedBall w.center w.radius) →
      ∃! q, T ⊆ D.compSet (w.label q) k

private theorem eventually_limit_partition (hQ : IsClosed Q) {z : E}
    (hz : z ∉ Q) (i : ↥(D.atlas.immersion ⁻¹' {z}) → D.atlas.ι)
    (hi : ∀ q, q.val ∈ range (D.atlas.ιMap (i q)) ∧ z ∈ D.atlas.D (i q) ∩ D.atlas.U (i q))
    (hsep : Pairwise fun q q' ↦ z ∉ D.atlas.O (i q) (i q'))
    (hfin : (D.atlas.immersion ⁻¹' {z}).Finite) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Metric.closedBall z r ⊆ Qᶜ ∧
      ∀ y, D.atlas.immersion y ∈ Metric.closedBall z r →
        ∃! q, y ∈ range (D.atlas.ιMap (i q)) := by
  let := hfin.to_subtype
  let U := ⋃ q, range (D.atlas.ιMap (i q))
  have hU : IsOpen U := isOpen_iUnion fun q ↦ (D.atlas.ιMap_isOpenEmbedding _).isOpen_range
  obtain ⟨R, hR, hRQ⟩ := Metric.isOpen_iff.mp hQ.isOpen_compl z hz
  let K := Metric.closedBall z (R / 2)
  have hKQ : K ⊆ Qᶜ := (Metric.closedBall_subset_ball (half_lt_self hR)).trans hRQ
  have hc := D.isCompact_preimage K (isCompact_closedBall _ _) hKQ
  let Bad := D.atlas.immersion '' ((D.atlas.immersion ⁻¹' K) ∩ Uᶜ)
  have hBad : IsClosed Bad :=
    ((hc.inter_right hU.isClosed_compl).image D.atlas.continuous_immersion).isClosed
  have hzBad : z ∉ Bad := by
    rintro ⟨y, ⟨_, hy⟩, he⟩
    exact hy (mem_iUnion.mpr ⟨⟨y, he⟩, (hi _).1⟩)
  obtain ⟨s, hs, hsB⟩ := Metric.isOpen_iff.mp hBad.isOpen_compl z hzBad
  have hpair (q q') : ∀ᶠ r : ℝ in 𝓝[>] 0, q ≠ q' →
      Disjoint (Metric.closedBall z r) (D.atlas.O (i q) (i q')) := by
    by_cases hn : q = q'
    · exact .of_forall fun _ hne ↦ (hne hn).elim
    obtain ⟨C, hC, hO⟩ := D.atlas.isClosed_O_in_inter (i q) (i q')
    have hnC : z ∉ C := fun h ↦ hsep hn (hO.symm ▸ ⟨⟨(hi q).2, (hi q').2⟩, h⟩)
    obtain ⟨a, ha, haC⟩ := Metric.isOpen_iff.mp hC.isOpen_compl z hnC
    filter_upwards [Ioo_mem_nhdsGT ha] with r hr _
    rw [hO]
    exact disjoint_left.mpr fun _ hx hx' ↦ haC (Metric.closedBall_subset_ball hr.2 hx) hx'.2
  filter_upwards [Ioo_mem_nhdsGT (half_pos hR), Ioo_mem_nhdsGT hs,
    eventually_all.mpr fun q ↦ eventually_all.mpr (hpair q)] with r hr hrs hp
  have hrK : Metric.closedBall z r ⊆ K := Metric.closedBall_subset_closedBall hr.2.le
  refine ⟨hrK.trans hKQ, fun y hy ↦ ?_⟩
  have hyU : y ∈ U := by
    by_contra hn
    exact hsB (Metric.closedBall_subset_ball hrs.2 hy) ⟨y, ⟨hrK hy, hn⟩, rfl⟩
  obtain ⟨q, hq⟩ := mem_iUnion.mp hyU
  refine ⟨q, hq, fun q' hq' ↦ ?_⟩
  by_contra hne
  obtain ⟨a, ha⟩ := hq'
  obtain ⟨b, hb⟩ := hq
  have ho := ((D.atlas.ιMap_eq_iff _ _ a b).mp (ha.trans hb.symm)).2
  rw [← D.atlas.immersion_comp_ιMap, ha] at ho
  exact disjoint_left.mp (hp q' q hne) hy ho

variable {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k_seq t_seq : ℕ → ℝ}
    {Λ : Measure E} {A : Set E} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C : ℝ} {B : ℝ → ℝ}

private theorem eventually_in_open {K U : Set E}
    (hsel : HasGaussianBlowupSelection F μ y T k_seq t_seq S W (ν (-1)) Λ C B)
    (hK : IsCompact K) (hU : IsOpen U) (hcov : K ∩ (ν (-1)).support ⊆ U) :
    ∀ᶠ k in atTop, ∀ x, (S (D.diag k)).position x ∈ K → (S (D.diag k)).position x ∈ U := by
  have hsub : K ∩ Uᶜ ⊆ (ν (-1)).supportᶜ := fun _ hx h ↦ hx.2 (hcov ⟨hx.1, h⟩)
  obtain ⟨a, ha, hnear⟩ := (hK.inter_right hU.isClosed_compl).exists_thickening_subset_open
    Measure.isClosed_support.isOpen_compl hsub
  have ht : TendstoLocallyHausdorff (fun k ↦ range (S k).position) (ν (-1)).support :=
    hsel.1.2.2.2.2.2.2.2.1
  filter_upwards [D.strictMono_diag.tendsto_atTop.eventually (ht K hK a ha)] with k hk x hx
  by_contra hn
  obtain ⟨p, hp, hxp⟩ := Metric.mem_thickening_iff.mp (hk.1 ⟨hx, mem_range_self x⟩)
  exact hnear (Metric.mem_thickening_iff.mpr ⟨_, ⟨hx, hn⟩, by rwa [dist_comm]⟩) hp

variable [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]

private theorem exists_window_at (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k_seq t_seq S W (ν (-1)) Λ C B)
    (hQ : IsClosed Q) {z : E} (hz : z ∈ (ν (-1)).support \ Q) :
    ∃ w : D.FiberWindow, w.center = z ∧ ∀ᶠ k in atTop, w.MaterialAt k := by
  obtain ⟨i, hi, hsep, ρ, hρ, hwin, hev⟩ := D.exists_fiber_material_cover h hsel hz
  have hf := (D.atlas.fiber_finite_and_card_eq z (D.fiber_finite z hz)).1
  let := hf.to_subtype
  obtain ⟨r, hr, hrQ, hlim⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 ρ from
    Ioo_mem_nhdsGT hρ).and (D.eventually_limit_partition hQ hz.2 i hi hsep hf)).exists
  have hsub (q) : Metric.closedBall z r ⊆ D.atlas.U (i q) :=
    (Metric.closedBall_subset_closedBall hr.2.le).trans (hwin q)
  let V q := range (D.atlas.ιMap (i q))
  let w : D.FiberWindow :=
    { center := z
      regular := hz
      radius := r
      radius_pos := hr.1
      avoids := hrQ
      label := i
      represents := fun q ↦ (hi q).1
      inside := hsub
      unique := hlim
      connected := fun T hT hmap ↦ unique_label_of_connected hT V V
        (fun q ↦ (D.atlas.ιMap_isOpenEmbedding _).isOpen_range)
        (fun _ _ _ ↦ Iff.rfl) (fun x hx ↦ hlim x (hmap hx)) }
  refine ⟨w, rfl, ?_⟩
  have hopen (q) : ∀ᶠ k in atTop,
      IsOpen (D.compSet (i q) k ∩ (S (D.diag k)).position ⁻¹' D.atlas.U (i q)) := by
    obtain ⟨_, _, hk⟩ := D.eventually_embedded_compSet (i q)
    exact hk.mono fun _ h' ↦ h'.2.1
  filter_upwards [hev, eventually_all.mpr hopen,
    eventually_all.mpr fun q ↦ D.eventually_sheet_hits (i q) (hi q).2
      (by linarith [hr.1] : 0 < r / 4)] with k hk ho hh
  have hu (x) (hx : (S (D.diag k)).position x ∈ Metric.closedBall z r) :=
    hk.2 x (Metric.closedBall_subset_ball hr.2 hx)
  refine ⟨hh, hu, fun T hT hmap ↦ ?_⟩
  exact unique_label_of_connected hT (fun q ↦ D.compSet (i q) k) _ ho
    (fun x hx q ↦ and_iff_left (hsub q (hmap hx))) (fun x hx ↦ hu x (hmap hx))

/-- Finite chart windows for a compact set away from the punctures.
The quarter-radius balls cover the limit and eventually the entire material
over K. The uniform margin δ allows the center of a seam to move within
either cover. The finset contains exactly the chart indices used. -/
public theorem exists_compact_material_cover (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k_seq t_seq S W (ν (-1)) Λ C B)
    (hQ : IsClosed Q) {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ) :
    ∃ (n : ℕ) (w : Fin n → D.FiberWindow) (s : Finset D.atlas.ι) (δ : ℝ),
      0 < δ ∧ (∀ j, (w j).center ∈ K ∧ δ < (w j).radius / 4) ∧
      (∀ i, i ∈ s ↔ ∃ j q, (w j).label q = i) ∧
      (∀ p ∈ K ∩ (ν (-1)).support, ∃ j, p ∈ Metric.ball (w j).center ((w j).radius / 4) ∧
        Metric.closedBall p δ ⊆ Metric.ball (w j).center ((w j).radius / 2)) ∧
      ∀ᶠ k in atTop, (∀ j, (w j).MaterialAt k) ∧
        (∀ i ∈ s, D.tailIdx i ≤ k ∧ IsClosed (D.compSet i k) ∧
          IsOpen (D.compSet i k ∩ (S (D.diag k)).position ⁻¹' D.atlas.U i) ∧
          IsClosedEmbedding ((D.compSet i k).domRestrict (S (D.diag k)).position)) ∧
        ∀ x, (S (D.diag k)).position x ∈ K →
          ∃ j, (S (D.diag k)).position x ∈ Metric.ball (w j).center ((w j).radius / 4) ∧
            Metric.closedBall ((S (D.diag k)).position x) δ ⊆
              Metric.ball (w j).center ((w j).radius / 2) := by
  classical
  let L := K ∩ (ν (-1)).support
  have hL : IsCompact L := hK.inter_right Measure.isClosed_support
  choose u hu he using fun p : ↥L ↦
    D.exists_window_at h hsel hQ (z := p.val) ⟨p.property.2, hKQ p.property.1⟩
  let V (p : ↥L) := Metric.ball (u p).center ((u p).radius / 4)
  have hcov : L ⊆ ⋃ p, V p := by
    intro x hx
    let p : ↥L := ⟨x, hx⟩
    refine mem_iUnion.mpr ⟨p, ?_⟩
    unfold V
    rw [hu]
    exact Metric.mem_ball_self (by linarith [(u p).radius_pos])
  obtain ⟨t, ht⟩ := hL.elim_finite_subcover V (fun _ ↦ Metric.isOpen_ball) hcov
  let e := t.equivFin.symm
  let w : Fin t.card → D.FiberWindow := fun j ↦ u (e j).val
  have hδ (j) : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < (w j).radius / 4 :=
    (eventually_lt_nhds (by linarith [(w j).radius_pos])).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδpos, hδsmall⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from
    self_mem_nhdsWithin).and (eventually_all.mpr hδ)).exists
  have hs : (⋃ j, range (w j).label).Finite := by
    refine finite_iUnion fun j ↦ ?_
    let := (D.atlas.fiber_finite_and_card_eq _
      (D.fiber_finite _ (w j).regular)).1.to_subtype
    exact finite_range _
  have hinner (p : E) (hp : p ∈ ⋃ x ∈ t, V x) :
      ∃ j, p ∈ Metric.ball (w j).center ((w j).radius / 4) ∧
        Metric.closedBall p δ ⊆ Metric.ball (w j).center ((w j).radius / 2) := by
    obtain ⟨x, hxt, hx⟩ := mem_iUnion₂.mp hp
    let j := e.symm ⟨x, hxt⟩
    have hpj : p ∈ Metric.ball (w j).center ((w j).radius / 4) := by
      simpa only [w, j, Equiv.apply_symm_apply] using hx
    refine ⟨j, hpj, fun y hy ↦ Metric.mem_ball.mpr ?_⟩
    linarith [Metric.mem_closedBall.mp hy, Metric.mem_ball.mp hpj,
      hδsmall j, dist_triangle y p (w j).center]
  refine ⟨t.card, w, hs.toFinset, δ, hδpos, fun j ↦ ⟨?_, hδsmall j⟩, ?_,
    fun p hp ↦ hinner p (ht hp), ?_⟩
  · change (u (e j).val).center ∈ K
    rw [hu]
    exact (e j).val.property.1
  · intro i
    rw [hs.mem_toFinset, mem_iUnion]
    rfl
  have hcharts (i : D.atlas.ι) : ∀ᶠ k in atTop, D.tailIdx i ≤ k ∧ IsClosed (D.compSet i k) ∧
      IsOpen (D.compSet i k ∩ (S (D.diag k)).position ⁻¹' D.atlas.U i) ∧
      IsClosedEmbedding ((D.compSet i k).domRestrict (S (D.diag k)).position) := by
    obtain ⟨_, _, hi⟩ := D.eventually_embedded_compSet i
    filter_upwards [eventually_ge_atTop (D.tailIdx i), hi] with k hk hk'
    exact ⟨hk, hk'.1, hk'.2.1, hk'.2.2.1⟩
  have ho : IsOpen (⋃ p ∈ t, V p) := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  filter_upwards [eventually_all.mpr (fun j ↦ he (e j).val),
      hs.toFinset.eventually_all.mpr (fun i _ ↦ hcharts i),
      D.eventually_in_open hsel hK ho ht] with k hk hk' hmat
  exact ⟨hk, hk', fun x hx ↦ hinner _ (hmat x hx)⟩

end LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData
