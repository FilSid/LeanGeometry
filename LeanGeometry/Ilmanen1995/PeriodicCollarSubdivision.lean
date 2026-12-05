module

public import LeanGeometry.Ilmanen1995.InnerPolygonAnnulus
public import LeanGeometry.Ilmanen1995.PeriodicChordBandBranches
import Mathlib.Order.Interval.Set.Union
import all LeanGeometry.Ilmanen1995.PolygonChordRefinement -- for closed interval coverage by ordered nodes

/-! # Gluing the actual bands over a subdivided circular collar -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set Topology

local notation "S¹" => AddCircle (1 : ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "π₁" => ((↑) : ℝ → S¹)

private theorem unit_period_real_eq_or_wrap {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (h : (s : S¹) = (t : S¹)) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have hinj {u v : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (hv : v ∈ Ico (0 : ℝ) 1) :
      (u : S¹) = (v : S¹) → u = v :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
      (by simpa only [zero_add] using hu) (by simpa only [zero_add] using hv)).mp
  rcases hs.2.eq_or_lt with h₁ | h₁ <;> rcases ht.2.eq_or_lt with h₂ | h₂
  · exact Or.inl (h₁.trans h₂.symm)
  · exact Or.inr (Or.inr ⟨h₁,hinj ⟨ht.1,h₂⟩ ⟨le_rfl,zero_lt_one⟩
      (by simpa only [h₁,AddCircle.coe_period,AddCircle.coe_zero] using h.symm)⟩)
  · exact Or.inr (Or.inl ⟨hinj ⟨hs.1,h₁⟩ ⟨le_rfl,zero_lt_one⟩
      (by simpa only [h₂,AddCircle.coe_period,AddCircle.coe_zero] using h),h₂⟩)
  · exact Or.inl (hinj ⟨hs.1,h₁⟩ ⟨ht.1,h₂⟩ h)

/-- Projecting ordered closed intervals of one period to the circle,
the only shared points are shared projected endpoints. This includes the
two endpoint representatives of the periodic seam. -/
public theorem unitPeriodic_closedArcs_inter_eq_common_endpoints
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c) (hd : d ≤ 1)
    (hab : a ≤ b) (hcd : c ≤ d) (hOrder : b ≤ c ∨ d ≤ a) :
    (π₁ '' Icc a b) ∩ (π₁ '' Icc c d) =
      ({(a : S¹),(b : S¹)} : Set S¹) ∩ {(c : S¹),(d : S¹)} := by
  apply subset_antisymm
  · rintro _ ⟨⟨s,hs,rfl⟩,⟨t,ht,h⟩⟩
    have hS : s ∈ I := ⟨ha.trans hs.1,hs.2.trans hb⟩
    have hT : t ∈ I := ⟨hc.trans ht.1,ht.2.trans hd⟩
    have endp {l r x : ℝ} (hx : x = l ∨ x = r) : (x : S¹) ∈ ({(l : S¹),(r : S¹)} : Set S¹) :=
      hx.elim (fun he ↦ he ▸ mem_insert _ _) (fun he ↦ he ▸ mem_insert_of_mem _ (mem_singleton _))
    rcases unit_period_real_eq_or_wrap hS hT h.symm with he | ⟨hs₀,ht₁⟩ | ⟨hs₁,ht₀⟩
    · subst t
      rcases hOrder with hO | hO
      · exact ⟨endp (Or.inr (le_antisymm hs.2 (hO.trans ht.1))),
          endp (Or.inl (le_antisymm (hs.2.trans hO) ht.1))⟩
      · exact ⟨endp (Or.inl (le_antisymm (ht.2.trans hO) hs.1)),
          endp (Or.inr (le_antisymm ht.2 (hO.trans hs.1)))⟩
    · have hsa : s = a := by linarith [hs.1]
      have htd : t = d := by linarith [ht.2]
      exact ⟨endp (Or.inl hsa),h ▸ endp (Or.inr htd)⟩
    · have hsb : s = b := by linarith [hs.2]
      have htc : t = c := by linarith [ht.1]
      exact ⟨endp (Or.inr hsb),h ▸ endp (Or.inl htc)⟩
  · rintro z ⟨hz₁,hz₂⟩
    have fromEnds {l r : ℝ} (hlr : l ≤ r)
        (hz : z ∈ ({(l : S¹),(r : S¹)} : Set S¹)) : z ∈ π₁ '' Icc l r := by
      rcases mem_insert_iff.mp hz with he | he
      · exact ⟨l,left_mem_Icc.mpr hlr,he.symm⟩
      · exact ⟨r,right_mem_Icc.mpr hlr,(mem_singleton_iff.mp he).symm⟩
    exact ⟨fromEnds hab hz₁,fromEnds hcd hz₂⟩

/-- Restrict the genuine closed collar band to a set of angles of the
same collar. All bands over subdivisions use this common ambient graph. -/
@[expose] public def collarGraphStripOver {X C : Type*} [TopologicalSpace X] [TopologicalSpace C]
    (e : OpenPartialHomeomorph X (C × ℝ)) (g : C → ℝ) (A : Set C) : Set X :=
  collarGraphStrip e g ∩ {y | (e y).1 ∈ A}

/-- A real subdivision covering one period gives an exact cover of the
entire closed annular strip by the corresponding restricted bands. -/
public theorem iUnion_collarGraphStripOver_periodicArcs {X ι : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X (S¹ × ℝ)) (g : S¹ → ℝ) (l r : ι → ℝ)
    (hCover : I ⊆ ⋃ i, Icc (l i) (r i)) :
    (⋃ i, collarGraphStripOver e g (π₁ '' Icc (l i) (r i))) = collarGraphStrip e g := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hπ : π₁ '' I = univ := by
    simpa only [zero_add] using (AddCircle.coe_image_Icc_eq (a := (0 : ℝ)) (p := (1 : ℝ)))
  apply subset_antisymm
  · intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact hi.1
  · intro y hy
    have hAng : (e y).1 ∈ π₁ '' I := hπ.symm ▸ mem_univ _
    obtain ⟨t,ht,he⟩ := hAng
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hCover ht)
    exact mem_iUnion.mpr ⟨i,hy,t,hi,he⟩

/-- Two restricted bands over disjoint interiors meet in exactly their
common material normal fibers. The formula identifies the entire fiber
at a shared endpoint, including the periodic seam. -/
public theorem collarGraphStripOver_periodicArcs_inter {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X (S¹ × ℝ)) (g : S¹ → ℝ) {R : ℝ} (hR : 0 < R)
    (hTarget : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ e.target)
    (hHeight : ∀ θ, g θ ∈ Ioo (-R) 0)
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c) (hd : d ≤ 1)
    (hab : a ≤ b) (hcd : c ≤ d) (hOrder : b ≤ c ∨ d ≤ a) :
    collarGraphStripOver e g (π₁ '' Icc a b) ∩ collarGraphStripOver e g (π₁ '' Icc c d) =
      ⋃ θ : {θ : S¹ // θ ∈ ({(a : S¹),(b : S¹)} : Set S¹) ∩ {(c : S¹),(d : S¹)}},
        e.symm '' ({θ.val} ×ˢ Icc (g θ.val) 0) := by
  let A := π₁ '' Icc a b
  let B := π₁ '' Icc c d
  let D : Set S¹ := ({(a : S¹),(b : S¹)} : Set S¹) ∩ {(c : S¹),(d : S¹)}
  have hD : A ∩ B = D := unitPeriodic_closedArcs_inter_eq_common_endpoints ha hb hc hd hab hcd hOrder
  have hBand (z : S¹ × ℝ) (hz : z.2 ∈ Icc (g z.1) 0) : z ∈ e.target :=
    hTarget ⟨mem_univ _,(hHeight z.1).1.trans_le hz.1,hz.2.trans_lt hR⟩
  apply subset_antisymm
  · rintro y ⟨⟨hy,hyA⟩,_,hyB⟩
    have hyD : (e y).1 ∈ D := hD ▸ (show (e y).1 ∈ A ∩ B from ⟨hyA,hyB⟩)
    exact mem_iUnion.mpr ⟨⟨(e y).1,hyD⟩,e y,⟨rfl,hy.2⟩,e.left_inv hy.1⟩
  · intro y hy
    obtain ⟨θ,z,hz,rfl⟩ := mem_iUnion.mp hy
    have hEq : z.1 = θ.val := hz.1
    have hzG : z.2 ∈ Icc (g z.1) 0 := hEq.symm ▸ hz.2
    have hzT := hBand z hzG
    have hGraph : e.symm z ∈ collarGraphStrip e g := by
      change e.symm z ∈ e.source ∧ (e (e.symm z)).2 ∈ Icc (g (e (e.symm z)).1) 0
      rw [e.right_inv hzT]
      exact ⟨e.map_target hzT,hzG⟩
    have hzAng : (e (e.symm z)).1 ∈ A ∩ B := by
      rw [e.right_inv hzT,hEq,hD]
      exact θ.property
    exact ⟨⟨hGraph,hzAng.1⟩,⟨hGraph,hzAng.2⟩⟩

/-- A refined affine chord has exactly the angular interval read by
its two refined endpoints. The real angle lift is used only on the
original closed chord. -/
public theorem angular_image_of_refined_collar_chord
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : OpenPartialHomeomorph X (S¹ × ℝ)) (u v : X) (q : X → ℝ)
    (hLift : ∀ s ∈ I, (q (lineMap u v s) : S¹) = (e (lineMap u v s)).1)
    (hC : ContinuousOn (q ∘ lineMap u v) I)
    (hMono : MonotoneOn (q ∘ lineMap u v) I)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    (Prod.fst ∘ e) '' segment ℝ (lineMap u v s) (lineMap u v t) =
      π₁ '' Icc (q (lineMap u v s)) (q (lineMap u v t)) := by
  let l : ℝ →ᵃ[ℝ] X := lineMap u v
  have hstI : Icc s t ⊆ I := Icc_subset_Icc hs.1 ht.2
  have ha : segment ℝ (l s) (l t) = l '' Icc s t := by
    rw [← convexHull_pair, ← image_pair, ← l.image_convexHull,convexHull_pair,segment_eq_Icc hst]
  have he : (Prod.fst ∘ e ∘ l) '' Icc s t = (π₁ ∘ q ∘ l) '' Icc s t :=
    (show EqOn (Prod.fst ∘ e ∘ l) (π₁ ∘ q ∘ l) (Icc s t) from
      fun y hy ↦ (hLift y (hstI hy)).symm).image_eq
  rw [ha,image_image]
  change (Prod.fst ∘ e ∘ l) '' Icc s t = _
  calc
    _ = (π₁ ∘ q ∘ l) '' Icc s t := he
    _ = π₁ '' ((q ∘ l) '' Icc s t) := (image_image π₁ (q ∘ l) (Icc s t)).symm
    _ = _ := congrArg (Set.image π₁)
      ((hC.mono hstI).image_Icc_of_monotoneOn hst (hMono.mono hstI))

/-- The height graph over a genuine inner chord recovers the actual
height of its points. This is the identification needed before using
the same annular strip for the neighboring refined chords. -/
public theorem collarGraphHeight_eq_of_inner_wall
    {X C : Type*} [TopologicalSpace X] [TopologicalSpace C]
    (e : OpenPartialHomeomorph X (C × ℝ)) (g : C → ℝ)
    (hTarget : ∀ θ, (θ,g θ) ∈ e.target) {y : X}
    (hy : y ∈ range (fun θ ↦ e.symm (θ,g θ))) :
    y ∈ e.source ∧ (e y).2 = g (e y).1 := by
  obtain ⟨θ,rfl⟩ := hy
  exact ⟨e.map_target (hTarget θ),by rw [e.right_inv (hTarget θ)]⟩

/-- The genuine affine subdivisions of all original chords induce a
partition of the actual annular band. The angular coordinates of each
new endpoint determine its exact closed arc. Distinct bands meet only
along the full physical fibers at their shared periodic endpoints. -/
public theorem collarGraphStrip_over_refined_chords
    {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : OpenPartialHomeomorph X (S¹ × ℝ)) (g : S¹ → ℝ) {R : ℝ} (hR : 0 < R)
    (hTarget : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ e.target)
    (hHeight : ∀ θ, g θ ∈ Ioo (-R) 0)
    (u v : ι → X) (A B : ι → ℝ)
    (hRange : ∀ i, 0 ≤ A i ∧ B i ≤ 1)
    (hCover : I ⊆ ⋃ i, Icc (A i) (B i))
    (hOrder : ∀ i j, i ≠ j → B i ≤ A j ∨ B j ≤ A i)
    (q : ι → X → ℝ)
    (hLift : ∀ i s, s ∈ I → (q i (lineMap (u i) (v i) s) : S¹) = (e (lineMap (u i) (v i) s)).1)
    (hC : ∀ i, ContinuousOn (q i ∘ lineMap (u i) (v i)) I)
    (hMono : ∀ i, StrictMonoOn (q i ∘ lineMap (u i) (v i)) I)
    (hStart : ∀ i, q i (u i) = A i) (hEnd : ∀ i, q i (v i) = B i)
    (n : ι → ℕ) (hn : ∀ i, 0 < n i) (p : ∀ i, Fin (n i+1) → ℝ)
    (hp : ∀ i, StrictMono (p i)) (hp₀ : ∀ i, p i 0 = 0) (hp₁ : ∀ i, p i (Fin.last (n i)) = 1) :
    let chord (f : Σ i, Fin (n i)) :=
      segment ℝ (lineMap (u f.1) (v f.1) (p f.1 f.2.castSucc))
        (lineMap (u f.1) (v f.1) (p f.1 f.2.succ))
    let l (f : Σ i, Fin (n i)) := q f.1 (lineMap (u f.1) (v f.1) (p f.1 f.2.castSucc))
    let r (f : Σ i, Fin (n i)) := q f.1 (lineMap (u f.1) (v f.1) (p f.1 f.2.succ))
    let arc (f : Σ i, Fin (n i)) := π₁ '' Icc (l f) (r f)
    let ends (f : Σ i, Fin (n i)) : Set S¹ := {(l f : S¹),(r f : S¹)}
    (∀ f, (Prod.fst ∘ e) '' chord f = arc f) ∧
      (⋃ f, collarGraphStripOver e g (arc f)) = collarGraphStrip e g ∧
      ∀ f k, f ≠ k → collarGraphStripOver e g (arc f) ∩ collarGraphStripOver e g (arc k) =
        ⋃ θ : {θ : S¹ // θ ∈ ends f ∩ ends k}, e.symm '' ({θ.val} ×ˢ Icc (g θ.val) 0) := by
  intro chord l r arc ends
  let s (i : ι) (j : Fin (n i+1)) := q i (lineMap (u i) (v i) (p i j))
  have hpI (i : ι) (j : Fin (n i+1)) : p i j ∈ I :=
    ⟨hp₀ i ▸ (hp i).monotone (Fin.zero_le j),hp₁ i ▸ (hp i).monotone (Fin.le_last j)⟩
  have hs (i : ι) : StrictMono (s i) :=
    fun j k hjk ↦ hMono i (hpI i j) (hpI i k) (hp i hjk)
  have hs₀ (i : ι) : s i 0 = A i := by simp only [s,hp₀,lineMap_apply_zero,hStart]
  have hs₁ (i : ι) : s i (Fin.last (n i)) = B i := by
    simp only [s,hp₁,lineMap_apply_one,hEnd]
  have hEnds (f : Σ i, Fin (n i)) : A f.1 ≤ l f ∧ r f ≤ B f.1 :=
    ⟨hs₀ f.1 ▸ (hs f.1).monotone (Fin.zero_le f.2.castSucc),
      hs₁ f.1 ▸ (hs f.1).monotone (Fin.le_last f.2.succ)⟩
  have hSubCover : I ⊆ ⋃ f, Icc (l f) (r f) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hCover hx)
    have hi' : x ∈ Icc (s i 0) (s i (Fin.last (n i))) := by rwa [hs₀,hs₁]
    obtain ⟨j,hj⟩ := parameter_in_closed_interval_cell (hn i) (s i) (hs i) hi'
    exact mem_iUnion.mpr ⟨⟨i,j⟩,hj⟩
  have hSubOrder (f k : Σ i, Fin (n i)) (hfk : f ≠ k) : r f ≤ l k ∨ r k ≤ l f := by
    rcases f with ⟨i,j⟩
    rcases k with ⟨i',j'⟩
    by_cases hi : i = i'
    · subst i'
      have hj : j ≠ j' := fun h ↦ hfk (congrArg (Sigma.mk i) h)
      rcases lt_or_gt_of_ne hj with hjl | hjr
      · exact Or.inl ((hs i).monotone (show j.succ ≤ j'.castSucc from hjl))
      · exact Or.inr ((hs i).monotone (show j'.succ ≤ j.castSucc from hjr))
    · exact (hOrder i i' hi).imp
        (fun h ↦ (hEnds ⟨i,j⟩).2.trans (h.trans (hEnds ⟨i',j'⟩).1))
        (fun h ↦ (hEnds ⟨i',j'⟩).2.trans (h.trans (hEnds ⟨i,j⟩).1))
  exact ⟨fun f ↦ angular_image_of_refined_collar_chord e (u f.1) (v f.1) (q f.1)
      (hLift f.1) (hC f.1) (hMono f.1).monotoneOn (hpI f.1 _) (hpI f.1 _)
      (hp f.1 Fin.castSucc_lt_succ).le,
    iUnion_collarGraphStripOver_periodicArcs e g l r hSubCover,
    fun f k hfk ↦ collarGraphStripOver_periodicArcs_inter e g hR hTarget hHeight
      ((hRange f.1).1.trans (hEnds f).1) ((hEnds f).2.trans (hRange f.1).2)
      ((hRange k.1).1.trans (hEnds k).1) ((hEnds k).2.trans (hRange k.1).2)
      (hs f.1 Fin.castSucc_lt_succ).le (hs k.1 Fin.castSucc_lt_succ).le (hSubOrder f k hfk)⟩

/-- The actual periodic collar interpolation of a chord has the same
image as the closed graph strip restricted to its angular projection.
This identifies the locally smooth band with the global band used in
the intersection formula. -/
public theorem periodic_collar_chord_interpolation_image_eq_stripOver
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : OpenPartialHomeomorph X (S¹ × ℝ)) (g : S¹ → ℝ) {R : ℝ} (hR : 0 < R)
    (hTarget : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ e.target)
    (hHeight : ∀ θ, g θ ∈ Ioo (-R) 0)
    (u v : X)
    (hChord : ∀ t ∈ I, (e (lineMap u v t)).2 = g (e (lineMap u v t)).1) :
    let F (z : ℝ × ℝ) :=
      e.symm ((e (lineMap u v z.1)).1,(1-z.2)*(e (lineMap u v z.1)).2)
    F '' (I ×ˢ I) = collarGraphStripOver e g ((Prod.fst ∘ e) '' segment ℝ u v) := by
  intro F
  apply subset_antisymm
  · rintro _ ⟨⟨t,s⟩,hz,rfl⟩
    let θ := (e (lineMap u v t)).1
    let H := (1-s)*g θ
    have hLo : g θ ≤ H := by
      have hs : 1 - s ≤ 1 := sub_le_self _ hz.2.1
      simpa only [one_mul,H] using mul_le_mul_of_nonpos_right hs (hHeight θ).2.le
    have hHi : H ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz.2.2) (hHeight θ).2.le
    have hT : (θ,H) ∈ e.target :=
      hTarget ⟨mem_univ _,(hHeight θ).1.trans_le hLo,hHi.trans_lt hR⟩
    have he : F (t,s) = e.symm (θ,H) := by
      change e.symm (θ,(1-s)*(e (lineMap u v t)).2) = _
      rw [hChord t hz.1]
    have he' : e (F (t,s)) = (θ,H) := he ▸ e.right_inv hT
    refine ⟨⟨he.symm ▸ e.map_target hT,he'.symm ▸ ⟨hLo,hHi⟩⟩,?_⟩
    change (e (F (t,s))).1 ∈ (Prod.fst ∘ e) '' segment ℝ u v
    rw [he']
    exact mem_image_of_mem (Prod.fst ∘ e) (lineMap_mem_segment ℝ u v hz.1)
  · intro y hy
    obtain ⟨x,hx,hxθ⟩ := hy.2
    obtain ⟨t,ht,rfl⟩ := (segment_eq_image_lineMap ℝ u v).subset hx
    let θ := (e y).1
    let h := (e y).2
    have hθ : (e (lineMap u v t)).1 = θ := hxθ
    have hv : h ∈ Icc (g θ) 0 := hy.1.2
    have hneg : g θ < 0 := (hHeight θ).2
    have hDiv : h / g θ ∈ I := ⟨
      (le_div_iff_of_neg hneg).mpr (by simpa only [zero_mul] using hv.2),
      (div_le_iff_of_neg hneg).mpr (by simpa only [one_mul] using hv.1)⟩
    let s := 1 - h / g θ
    have hs : s ∈ I := ⟨sub_nonneg.mpr hDiv.2,sub_le_self _ hDiv.1⟩
    refine ⟨(t,s),⟨ht,hs⟩,?_⟩
    have hz : ((e (lineMap u v t)).1,(1-s)*(e (lineMap u v t)).2) = e y := by
      refine Prod.ext hθ ?_
      change (1-(1-h/g θ))*(e (lineMap u v t)).2 = h
      rw [hChord t ht,hθ,sub_sub_cancel,div_mul_cancel₀ _ hneg.ne]
    change e.symm _ = y
    rw [hz,e.left_inv hy.1.1]

/-- The actual two-triangle construction's canonical region agrees
with the angular restriction of the common annulus. -/
public theorem periodicCollarChordBandRegion_eq_stripOver
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : OpenPartialHomeomorph X (S¹ × ℝ)) (g : S¹ → ℝ) (u v : X)
    (hChord : ∀ t ∈ I, (e (lineMap u v t)).2 = g (e (lineMap u v t)).1) :
    periodicCollarChordBandRegion e u v =
      collarGraphStripOver e g ((Prod.fst ∘ e) '' segment ℝ u v) := by
  ext y
  constructor
  · rintro ⟨hy,t,ht,hθ,hh⟩
    rw [hChord t ht,← hθ] at hh
    exact ⟨⟨hy,hh⟩,lineMap u v t,lineMap_mem_segment ℝ u v ht,hθ.symm⟩
  · rintro ⟨⟨hy,hg⟩,w,hw,hθ⟩
    obtain ⟨t,ht,rfl⟩ := (segment_eq_image_lineMap ℝ u v).subset hw
    have hθ' : (e (lineMap u v t)).1 = (e y).1 := hθ
    refine ⟨hy,t,ht,hθ'.symm,?_⟩
    rw [hChord t ht,hθ']
    exact hg

end LeanGeometry.Ilmanen1995
