module

public import LeanGeometry.Ilmanen1995.RegularBallMarkedOriginalBankLimits
public import LeanGeometry.Ilmanen1995.MaterialBoundaryOpenEdgeCatalogSections
import all LeanGeometry.Ilmanen1995.MaterialSideGermGraphRayLabels
import all LeanGeometry.Ilmanen1995.MaterialBoundaryOpenEdgeCatalog

/-! # Global open-edge catalogue limits at an actual marked attachment -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff Topology

local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1
local notation "Plane" => ℝ × ℝ

/-- Read the positive outgoing parameter at either end in the original
normalized order of the same material edge. -/
@[expose] public def catalogOutgoingParameter (b : Bool) (t : ↥I°) : ↥I° :=
  if b then ⟨1-t.val,sub_pos.mpr t.property.2,sub_lt_self _ t.property.1⟩ else t

private theorem continuous_catalogOutgoingParameter (b : Bool) :
    Continuous (catalogOutgoingParameter b) := by
  cases b
  · exact continuous_id
  · exact (continuous_const.sub continuous_subtype_val).subtype_mk _

private theorem directedCatalogParameter_readout {M ι : Type*}
    {Γ : ι → ℝ → M} {n : ι → ℕ} {q : ∀ i, Fin (n i+1) → ℝ}
    (d : (Σ i, Fin (n i)) × Bool) (t : ↥I°) :
    periodicGraphEdgePath Γ q d.1 (catalogOutgoingParameter d.2 t).val =
      slitDirectedEdgePath (materialSlitEdgePath Γ q) d ⟨t.val,Ioo_subset_Icc_self t.property⟩ := by
  rcases d with ⟨d,b⟩
  cases b <;> rfl

private theorem catalog_limit_of_actual_tail {M L : Type*} [TopologicalSpace M]
    {A : Set M} {x : M} (hx : x ∈ closure A) (B : MaterialCenteredBankFamily A x Bool)
    (s : Bool) {path : I → M} (hPath : Continuous path) (h0 : path 0 = x)
    {p : ↥I° → M} (Bcat : MaterialOpenEdgeLiftCatalog A p L)
    (b : Bool)
    (hRead : ∀ t : ↥I°, p (catalogOutgoingParameter b t) =
      path ⟨t.val,Ioo_subset_Icc_self t.property⟩)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (tail : ↥(Icc (0 : ℝ) η) → MaterialCutOpen A)
    (hProj : ∀ t, (tail t).project.val = path ⟨t.val,t.property.1,t.property.2.trans hη1⟩)
    (hOn : ∀ t, (tail t).side.IsOn (B.banks.bank s)) :
    ∃ l : L,
      (∀ᶠ t : ↥I° in comap (Subtype.val : ↥I° → ℝ) (𝓝[Ioi 0] 0),
        (Bcat.lift l (catalogOutgoingParameter b t)).side.IsOn (B.banks.bank s)) ∧
      Tendsto (fun t : ↥I° ↦ Bcat.lift l (catalogOutgoingParameter b t))
        (comap (Subtype.val : ↥I° → ℝ) (𝓝[Ioi 0] 0))
        (𝓝 (⟨⟨x,hx⟩,MaterialBankGerm.ofBank B s⟩ : MaterialCutOpen A)) := by
  obtain ⟨W,hW,hWeq⟩ := isOpen_induced_iff.mp (B.banks.isOpen_window.preimage hPath)
  have h0W : (0 : ℝ) ∈ W := by
    have h : (0 : I) ∈ path ⁻¹' B.banks.window := h0.symm ▸ B.banks.mem_window
    rw [← hWeq] at h
    exact h
  obtain ⟨ρ,hρ,hρW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds h0W)
  let ε := min ρ η / 2
  have hε : 0 < ε := half_pos (lt_min hρ hη)
  have hεη : ε ≤ η := (half_le_self (lt_min hρ hη).le).trans (min_le_right _ _)
  have hερ : ε ≤ ρ := (half_le_self (lt_min hρ hη).le).trans (min_le_left _ _)
  let J := ↥(Ioo (0 : ℝ) ε)
  let toOpen (t : J) : ↥I° := ⟨t.val,t.property.1,t.property.2.trans_le (hεη.trans hη1)⟩
  let toTail (t : J) : ↥(Icc (0 : ℝ) η) := ⟨t.val,t.property.1.le,t.property.2.le.trans hεη⟩
  let t₀ : J := ⟨ε/2,half_pos hε,half_lt_self hε⟩
  have hMatch : (tail (toTail t₀)).project.val = p (catalogOutgoingParameter b (toOpen t₀)) :=
    (hProj (toTail t₀)).trans (hRead (toOpen t₀)).symm
  obtain ⟨l,hl,_⟩ := Bcat.existsUnique_lift _ _ hMatch
  let u (t : J) := Bcat.lift l (catalogOutgoingParameter b (toOpen t))
  have hEq (t : J) : (u t).project.val = path ⟨t.val,Ioo_subset_Icc_self (toOpen t).property⟩ :=
    (Bcat.project_lift _ _).trans (hRead _)
  have hJ (t : J) : (u t).project.val ∈ B.banks.window := by
    have ht : t.val ∈ Metric.ball (0 : ℝ) ρ := by
      rw [Metric.mem_ball,Real.dist_0_eq_abs,abs_of_pos t.property.1]
      exact t.property.2.trans_le hερ
    rw [hEq]
    have hm : (⟨t.val,Ioo_subset_Icc_self (toOpen t).property⟩ : I) ∈ Subtype.val ⁻¹' W := hρW ht
    rwa [hWeq] at hm
  have hTo : Continuous toOpen := continuous_subtype_val.subtype_mk _
  have hC : Continuous u := (Bcat.continuous_lift l).comp
    ((continuous_catalogOutgoingParameter b).comp hTo)
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hOn₀ : (u t₀).side.IsOn (B.banks.bank s) := by
    change (Bcat.lift l (catalogOutgoingParameter b (toOpen t₀))).side.IsOn _
    rw [hl]
    exact hOn (toTail t₀)
  have hJOn : ∀ t, (u t).side.IsOn (B.banks.bank s) :=
    MaterialCutOpen.isOn_bank_of_preconnected_lift hC B.banks s hJ t₀ hOn₀
  let F0 := comap (Subtype.val : ↥I° → ℝ) (𝓝[Ioi 0] 0)
  have hEv : ∀ᶠ t : ↥I° in F0,
      (Bcat.lift l (catalogOutgoingParameter b t)).side.IsOn (B.banks.bank s) := by
    have hN : Tendsto (Subtype.val : ↥I° → ℝ) F0 (𝓝 0) :=
      (show Tendsto (Subtype.val : ↥I° → ℝ) F0 (𝓝[Ioi 0] 0) from tendsto_comap).mono_right nhdsWithin_le_nhds
    filter_upwards [hN.eventually (Iio_mem_nhds hε)] with t ht
    exact hJOn (⟨t.val,t.property.1,ht⟩ : J)
  refine ⟨l,hEv,MaterialCutOpen.tendsto_of_eventually_on_centered_bank ⟨x,hx⟩ B s ?_ hEv⟩
  apply tendsto_subtype_rng.mpr
  let inc (t : ↥I°) : I := ⟨t.val,Ioo_subset_Icc_self t.property⟩
  have hi : Tendsto inc F0 (𝓝 0) := by
    apply tendsto_subtype_rng.mpr
    exact (show Tendsto (Subtype.val : ↥I° → ℝ) F0 (𝓝[Ioi 0] 0) from tendsto_comap).mono_right
      nhdsWithin_le_nhds
  have hEq' : (fun t : ↥I° ↦ (Bcat.lift l (catalogOutgoingParameter b t)).project.val) =
      path ∘ inc := funext fun t ↦ (Bcat.project_lift _ _).trans (hRead _)
  change Tendsto (fun t : ↥I° ↦ (Bcat.lift l (catalogOutgoingParameter b t)).project.val) F0 (𝓝 x)
  rw [hEq',← h0]
  exact (hPath.tendsto 0).comp hi

private theorem inlet_sign_permutation
    {M ι : Type*} [TopologicalSpace M] {U : Set M}
    (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U) (α : ι → ℝ → M)
    {n : ι ⊕ F.Cut → ℕ} (p : ∀ i, Fin (n i+1) → ℝ) (d : Σ i, Fin (n i))
    (inlet : Bool ↪ F.RefinedOpenShoreLabel α p f d) :
    ∃ sign : Equiv.Perm Bool, ∀ s, (inlet s).val = some (sign s) := by
  classical
  obtain ⟨i,j⟩ := d
  cases i with
  | inl k =>
    have hNone (s : Bool) : (inlet s).val = none := by
      have hs := (inlet s).property
      cases he : (inlet s).val with
      | none => rfl
      | some t =>
        rw [he] at hs
        obtain ⟨q,hq⟩ := hs
        exact (Sum.inl_ne_inr (show (Sum.inl k : ι ⊕ F.Cut) = Sum.inr ⟨f,q⟩ from hq)).elim
    exact (Bool.false_ne_true (inlet.injective (Subtype.ext ((hNone false).trans (hNone true).symm)))).elim
  | inr c =>
    obtain ⟨g,k⟩ := c
    have hSame : g = f := by
      have h := (inlet false).property
      cases he : (inlet false).val with
      | none =>
        rw [he] at h
        obtain ⟨⟨u,hu⟩,_⟩ := h
        exact (Sum.inr_ne_inl (show (Sum.inr ⟨g,k⟩ : ι ⊕ F.Cut) = Sum.inl u from hu)).elim
      | some s =>
        rw [he] at h
        obtain ⟨u,hu⟩ := h
        exact congrArg Sigma.fst (Sum.inr.inj (show (Sum.inr ⟨g,k⟩ : ι ⊕ F.Cut) = Sum.inr ⟨f,u⟩ from hu))
    subst g
    let e := F.refinedOpenShoreLabelSlitEquiv α p f k j
    let g := e ∘ inlet
    have hI : Injective g := e.injective.comp inlet.injective
    refine ⟨Equiv.ofBijective g ⟨hI,Finite.surjective_of_injective hI⟩,fun s ↦ ?_⟩
    exact (congrArg Subtype.val (e.symm_apply_apply (inlet s))).symm

namespace RegularBallCoordinateArrangement

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

/-- Transfer the native marked-attachment limits to the already fixed
open-edge catalogue. The two distinct inlet labels each converge to
their respective center shore; the original ray on that shore converges
to the same germ. For a reverse port the catalogue is read at 1 minus
the outgoing parameter. -/
public theorem exists_marked_original_catalog_tail_limits
    (hr : 0 ≤ r) (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily U) [Finite (ConnectedComponents ↥U)]
    (j : ConnectedComponents ↥U → ℕ)
    (hCharts : ∀ f, F.chart f = materialComplexChart (S.charts (j f)))
    (hMin : ∀ f, PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))
    (f : ConnectedComponents ↥U) (k : Fin (F.cuts f).length) {z w : ℂ}
    (hDir : (z,w) = (F.cuts f)[k.val] ∨ (w,z) = (F.cuts f)[k.val])
    (hGraph : (F.chart f).symm z ∈ D.graph)
    {ι : Type*} [Finite ι] {α : ι → ℝ → M} {V : Set M} {n : ι ⊕ F.Cut → ℕ}
    {p : ∀ i, Fin (n i+1) → ℝ} (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
    (hCover : (⋃ d : Σ i, Fin (n i), periodicGraphClosedEdge (Sum.elim α F.path) p d) =
      D.graph ∪ ⋃ d : F.Cut, F.path d '' I)
    (hMark : (F.chart f).symm z ∈ V)
    (Cat : ∀ d : Σ i, Fin (n i),
      MaterialOpenEdgeLiftCatalog (F.finalFace f)
        (fun t : ↥I° ↦ periodicGraphEdgePath (Sum.elim α F.path) p d t.val)
        (F.RefinedOpenShoreLabel α p f d)) :
    let x := (F.chart f).symm z
    let A := F.finalFace f
    let Γ := Sum.elim α F.path
    ∃ (B : MaterialCenteredBankFamily A x Bool) (hxA : x ∈ closure A)
      (ports : Option Bool ↪ {d : (Σ i, Fin (n i)) × Bool // periodicEdgeEndpoint Γ p d = x}),
      ∃ (inlet : Bool ↪ F.RefinedOpenShoreLabel α p f (ports none).val.1)
        (original : ∀ s : Bool, F.RefinedOpenShoreLabel α p f (ports (some s)).val.1)
        (inletSign : Equiv.Perm Bool),
        (∀ s, (inlet s).val = some (inletSign s)) ∧
        ∀ s : Bool,
          let c : MaterialCutOpen A := ⟨⟨x,hxA⟩,MaterialBankGerm.ofBank B s⟩
          let l := comap (Subtype.val : ↥I° → ℝ) (𝓝[Ioi 0] 0)
          Tendsto (fun t ↦ (Cat (ports none).val.1).lift (inlet s)
            (catalogOutgoingParameter (ports none).val.2 t)) l (𝓝 c) ∧
          Tendsto (fun t ↦ (Cat (ports (some s)).val.1).lift (original s)
            (catalogOutgoingParameter (ports (some s)).val.2 t)) l (𝓝 c) := by
  classical
  intro x A Γ
  obtain ⟨B,hx,e,δ,hδ,hW,hBank,hDistinct,ports,hPorts,hLifts⟩ :=
    D.exists_marked_original_bank_tail_limits hr hC2 F j hCharts hMin f k hDir hGraph data hCover hMark
  let l := comap (Subtype.val : ↥I° → ℝ) (𝓝[Ioi 0] 0)
  let P (b : Option Bool) := slitDirectedEdgePath (materialSlitEdgePath Γ p) (ports b).val
  let lift (b : Option Bool) (u : F.RefinedOpenShoreLabel α p f (ports b).val.1) (t : ↥I°) :=
    (Cat (ports b).val.1).lift u (catalogOutgoingParameter (ports b).val.2 t)
  let c (s : Bool) : MaterialCutOpen A := ⟨⟨x,hx⟩,MaterialBankGerm.ofBank B s⟩
  have hChoice (s : Bool) (b : Option Bool) (hb : b = none ∨ b = some s) :
      ∃ label, (∀ᶠ t : ↥I° in l, (lift b label t).side.IsOn (B.banks.bank s)) ∧
        Tendsto (lift b label) l (𝓝 (c s)) := by
    obtain ⟨η,hη,hη1,L,_,hProj,hOn,_,_⟩ := hLifts s b hb
    have hC : Continuous (P b) := (data.directedPath_embedding _).continuous
    have h0 : P b 0 = x := (data.directedPath_start _).trans (ports b).property
    exact catalog_limit_of_actual_tail hx B s hC h0 (Cat (ports b).val.1) (ports b).val.2
      (directedCatalogParameter_readout (ports b).val) hη hη1 L hProj hOn
  choose inlet hInOn hIn using fun s ↦ hChoice s none (Or.inl rfl)
  choose original hOrigOn hOrig using fun s ↦ hChoice s (some s) (Or.inr rfl)
  have hInj : Injective inlet := by
    intro s t he
    have hNeBot : l.NeBot := by
      apply Filter.comap_neBot
      intro S hS
      obtain ⟨W,hW,hWS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hS
      obtain ⟨ε,hε,hεW⟩ := Metric.mem_nhds_iff.mp hW
      let u := min ε (1 : ℝ) / 2
      have hu : 0 < u := half_pos (lt_min hε zero_lt_one)
      have huε : u < ε := (half_lt_self (lt_min hε zero_lt_one)).trans_le (min_le_left _ _)
      have hu1 : u < 1 := (half_lt_self (lt_min hε zero_lt_one)).trans_le (min_le_right _ _)
      have huBall : u ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball,Real.dist_0_eq_abs,abs_of_pos hu]
        exact huε
      exact ⟨⟨u,hu,hu1⟩,hWS ⟨hεW huBall,hu⟩⟩
    let : l.NeBot := hNeBot
    by_contra h
    have hDual : ∀ᶠ u in l, (lift none (inlet s) u).side.IsOn (B.banks.bank t) := he.symm ▸ hInOn t
    obtain ⟨u,hu,hu'⟩ := ((hInOn s).and hDual).exists
    exact (lift none (inlet s) u).side.not_isOn_empty (MaterialBankGerm.isOn_mono
      (MaterialBankGerm.isOn_inter_iff.mpr ⟨hu,hu'⟩)
      (disjoint_iff_inter_eq_empty.mp (B.banks.disjoint_bank h)).subset)
  obtain ⟨inletSign,hSign⟩ := inlet_sign_permutation F f α p (ports none).val.1 ⟨inlet,hInj⟩
  exact ⟨B,hx,ports,⟨inlet,hInj⟩,original,inletSign,hSign,fun s ↦ ⟨hIn s,hOrig s⟩⟩

end RegularBallCoordinateArrangement
end LeanGeometry.Ilmanen1995
