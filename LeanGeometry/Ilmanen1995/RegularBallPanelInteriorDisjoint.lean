module

public import LeanGeometry.Ilmanen1995.RegularBallTrianglePanelIncidences
import Mathlib.Tactic.Linarith

/-! # Disjoint interiors in the actual cut-open material annulus -/

namespace LeanGeometry.Ilmanen1995.RegularBallSharedChordData

open Set Function Topology
open scoped unitInterval

local notation "Δ" => standardCoordinateTriangle

private theorem coordinateTriangleSide_range_interior_empty {X : Type*} [TopologicalSpace X]
    {L : Δ → X} (hc : Continuous L) (hi : Injective L) (j : Fin 3) :
    interior (range (fun t : I ↦ L (closedCoordinateTriangleSide j t))) = ∅ := by
  let S := range (fun t : I ↦ L (closedCoordinateTriangleSide j t))
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨t,rfl⟩ := interior_subset hx
  let z := closedCoordinateTriangleSide j t
  have hZ : z ∈ L ⁻¹' interior S := hx
  rcases isOpen_induced_iff.mp (isOpen_interior.preimage hc) with ⟨O,hO,hOE⟩
  have hzO : z.val ∈ O := by rwa [← hOE] at hZ
  let w (s : ℝ) : ℝ × ℝ :=
    ((1-s)*z.val.1+s/3,(1-s)*z.val.2+s/3)
  have hW : Continuous w := by unfold w; fun_prop
  have hW₀ : w 0 = z.val := by unfold w; simp
  have hn : w ⁻¹' O ∈ 𝓝 (0 : ℝ) :=
    hW.continuousAt.preimage_mem_nhds (hO.mem_nhds (hW₀.symm ▸ hzO))
  obtain ⟨ε,hε,hn⟩ := Metric.mem_nhds_iff.mp hn
  let s := min (ε/2) (1/2)
  have hs : 0 < s := lt_min (by linarith) (by norm_num)
  have hs₁ : s ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hsε : s < ε := (min_le_left _ _).trans_lt (by linarith)
  have hws : w s ∈ O := hn (by
    rw [Metric.mem_ball, Real.dist_eq,sub_zero,abs_of_pos hs]
    exact hsε)
  rcases z.property with ⟨⟨hz₁,_⟩,⟨hz₂,hz₁₂⟩⟩
  have hp : 0 < (w s).1 := by
    change 0 < (1-s)*z.val.1+s/3
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs₁) hz₁) (by linarith)
  have hq : 0 < (w s).2 := by
    change 0 < (1-s)*z.val.2+s/3
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs₁) hz₂) (by linarith)
  have hpq : (w s).1 + (w s).2 < 1 := by
    change (1-s)*z.val.1+s/3 + ((1-s)*z.val.2+s/3) < 1
    have he : (1-s)*(z.val.1+z.val.2) ≤ (1-s)*1 :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hs₁)
    linarith [mul_add (1-s) z.val.1 z.val.2]
  let y : Δ := ⟨w s,⟨⟨hp.le,by linarith⟩,⟨hq.le,by linarith⟩⟩⟩
  have hyO : y ∈ Subtype.val ⁻¹' O := hws
  have hy : L y ∈ interior S := by rwa [hOE] at hyO
  obtain ⟨u,hu⟩ := interior_subset hy
  have he : (closedCoordinateTriangleSide j u).val = w s := congrArg Subtype.val (hi hu)
  fin_cases j
  · have h := congrArg Prod.snd he
    change (0 : ℝ) = (w s).2 at h
    linarith
  · have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change 1-u.val = (w s).1 at h₁
    change u.val = (w s).2 at h₂
    linarith
  · have h := congrArg Prod.fst he
    change (0 : ℝ) = (w s).1 at h
    linarith

private theorem disjoint_interiors_of_inter_subset_side {X : Type*} [TopologicalSpace X]
    {L : Δ → X} (hc : Continuous L) (hi : Injective L) {S : Set X} (j : Fin 3)
    (h : range L ∩ S ⊆ range (fun t : I ↦ L (closedCoordinateTriangleSide j t))) :
    Disjoint (interior (range L)) (interior S) := by
  rw [disjoint_iff_inter_eq_empty,← interior_inter]
  apply subset_empty_iff.mp
  calc
    interior (range L ∩ S) ⊆ interior (range (fun t : I ↦ L (closedCoordinateTriangleSide j t))) :=
      interior_mono h
    _ = ∅ := coordinateTriangleSide_range_interior_empty hc hi j

variable {M E : Type*} [TopologicalSpace M] {U : Set M} {F : MaterialFaceSlitFamily U}
  {k : ℕ} {path : E → I → M} (d : RegularBallSharedChordData F k path)
  (f : ConnectedComponents ↥U)

local notation "X" => MaterialCutOpen (F.finalFace f)

/-- In the actual cut-open material surface every distinct pair among
the lifted native panel triangles has disjoint topological interiors.
This includes adjacent panels, shared diagonals, and the cyclic seam. -/
public theorem panelTriangle_interiors_pairwise_disjoint
    (L : d.Panel f → Fin 2 → Δ → X)
    (hEmb : ∀ i j, IsClosedEmbedding (L i j))
    (hCover : ∀ i, (⋃ j, range (L i j)) = materialAnnulusOver (d.C f).track.annulus (d.panelArc f i))
    (hInter : ∀ i, range (L i 0) ∩ range (L i 1) =
      range (fun t : I ↦ L i 0 (closedCoordinateTriangleSide 1 t)))
    (hLeft : ∀ i (t : I), L i 0 (closedCoordinateTriangleSide 2 t) =
      (d.C f).track.annulus (d.panelStart f i,t))
    (hRight : ∀ i (t : I), L i 1 (closedCoordinateTriangleSide 2 t) =
      (d.C f).track.annulus (d.panelFinish f i,unitInterval.symm t))
    (hDiag : ∀ i (t : I), L i 0 (closedCoordinateTriangleSide 1 t) =
      L i 1 (closedCoordinateTriangleSide 1 (unitInterval.symm t))) :
    Pairwise (Disjoint on fun p : d.Panel f × Fin 2 ↦ interior (range (L p.1 p.2))) := by
  classical
  let A := (d.C f).track.annulus
  have hAdjacent (i : d.Panel f) (b c : Fin 2) :
      Disjoint (interior (range (L i b))) (interior (range (L (d.panelNext f i) c))) := by
    let j := d.panelNext f i
    let θ := d.panelFinish f i
    have hJ : d.panelStart f j = θ := (d.panelFinish_eq_start_next f i).symm
    have hRight' : range (fun t : I ↦ A (θ,t)) ⊆
        range (fun t : I ↦ L i 1 (closedCoordinateTriangleSide 2 t)) := by
      rintro _ ⟨t,rfl⟩
      exact ⟨unitInterval.symm t,by
        change L i 1 (closedCoordinateTriangleSide 2 (unitInterval.symm t)) = A (θ,t)
        rw [hRight,unitInterval.symm_symm]⟩
    obtain ⟨h00,h11,h01,h10⟩ := d.consecutive_panelTriangle_intersections f L
      (fun i j ↦ (hEmb i j).injective) hCover hInter hLeft hRight hDiag i
    fin_cases b <;> fin_cases c
    · apply Disjoint.symm
      apply disjoint_interiors_of_inter_subset_side (hEmb j 0).continuous (hEmb j 0).injective 2
      change range (L j 0) ∩ range (L i 0) ⊆ _
      rw [inter_comm,h00]
      rintro _ rfl
      exact ⟨1,by
        change L j 0 (closedCoordinateTriangleSide 2 1) = A (θ,1)
        rw [hLeft,hJ]⟩
    · change Disjoint (interior (range (L i 0))) (interior (range (L j 1)))
      rw [disjoint_iff_inter_eq_empty,← interior_inter,h01,interior_empty]
    · apply disjoint_interiors_of_inter_subset_side (hEmb i 1).continuous (hEmb i 1).injective 2
      change range (L i 1) ∩ range (L j 0) ⊆ _
      rw [h10]
      exact hRight'
    · apply disjoint_interiors_of_inter_subset_side (hEmb i 1).continuous (hEmb i 1).injective 2
      change range (L i 1) ∩ range (L j 1) ⊆ _
      rw [h11]
      exact subset_trans (singleton_subset_iff.mpr (mem_range_self (0 : I))) hRight'
  rintro ⟨i,b⟩ ⟨j,c⟩ hne
  change Disjoint (interior (range (L i b))) (interior (range (L j c)))
  by_cases hij : i = j
  · subst j
    fin_cases b <;> fin_cases c
    · exact (hne rfl).elim
    · exact disjoint_interiors_of_inter_subset_side (hEmb i 0).continuous (hEmb i 0).injective 1
        (hInter i).subset
    · exact (disjoint_interiors_of_inter_subset_side (hEmb i 0).continuous (hEmb i 0).injective 1
        (hInter i).subset).symm
    · exact (hne rfl).elim
  · by_cases hab : d.panelNext f i = j
    · rw [← hab]
      exact hAdjacent i b c
    · by_cases hba : d.panelNext f j = i
      · rw [← hba]
        exact (hAdjacent j c b).symm
      · have h₁ : range (L i b) ⊆ materialAnnulusOver A (d.panelArc f i) :=
          hCover i ▸ subset_iUnion (fun n ↦ range (L i n)) b
        have h₂ : range (L j c) ⊆ materialAnnulusOver A (d.panelArc f j) :=
          hCover j ▸ subset_iUnion (fun n ↦ range (L j n)) c
        have hD := d.panelStrips_inter_next f i j hij
        dsimp only at hD
        rw [ite_eq_right hab,ite_eq_right hba] at hD
        apply Disjoint.mono (interior_subset.trans h₁) (interior_subset.trans h₂)
        exact disjoint_iff_inter_eq_empty.mpr hD

end LeanGeometry.Ilmanen1995.RegularBallSharedChordData
