module

public import LeanGeometry.Ilmanen1995.MaterialSlitVertexGermIncidence
public import LeanGeometry.Ilmanen1995.MaterialBankGerms

/-! # Reading actual sector labels from open-edge bank germs -/

namespace LeanGeometry.Ilmanen1995.MaterialSlitRadialBankBasis

open Filter Metric Set Topology

local notation "S¹" => AddCircle (1 : ℝ)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  {A : Set M} {x : M} {m : ℕ} (B : MaterialSlitRadialBankBasis A x m)

local notation "rayPoint" => fun t (i : Fin m) ↦
  B.chart (t • ((slitRayDirection B.base (B.nodes (Fin.castSucc i) : S¹) : Circle) : ℂ))

omit [T2Space M] in
private theorem ray_mem_window {s t : ℝ} (ht : t ∈ Ioo 0 s) (i : Fin m) :
    rayPoint t i ∈ B.window s := by
  refine mem_image_of_mem _ ?_
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,Circle.norm_coe,mul_one]
  exact ht.2

/-- Every open-edge side germ based at a nonzero point on a radial ray
reads exactly one sector of the fan. Its sector is one of the two
adjacent to that actual ray. -/
public theorem existsUnique_adjacentBank_isOn_of_ray
    {s t : ℝ} (hs : 0 < s) (hsR : s ≤ B.radius) (ht : t ∈ Ioo 0 s)
    (i : Fin m) (g : MaterialBankGerm A (rayPoint t i)) :
    ∃! j : Fin m, g.IsOn (B.bank s j) ∧ (i = j ∨ i = finRotate m j) := by
  obtain ⟨j,hj,hUnique⟩ := g.existsUnique_isOn_bank (B.localBanks hs hsR) (B.ray_mem_window ht i)
  have hj' : g.IsOn (B.bank s j) := hj
  have hAdj := (B.ray_mem_closure_bank_iff hs hsR (Ioo_subset_Ioc_self ht) i j).mp
    (MaterialBankGerm.mem_closure_of_isOn hj')
  exact ⟨j,⟨hj',hAdj⟩,fun l hl ↦ hUnique l hl.1⟩

omit [T2Space M] in
/-- The side germ at an actual nonzero ray point has the same sector
label after restricting either bank to any smaller window containing
that point. -/
public theorem isOn_bank_iff_of_ray_truncation
    {s r t : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hr : r ≤ B.radius)
    (ht : t ∈ Ioo 0 s) (i j : Fin m) (g : MaterialBankGerm A (rayPoint t i)) :
    g.IsOn (B.bank s j) ↔ g.IsOn (B.bank r j) := by
  let L := B.localBanks hs (hsr.trans hr)
  have hW : B.window s ∈ 𝓝 (rayPoint t i) := L.isOpen_window.mem_nhds (B.ray_mem_window ht i)
  rw [← B.bank_inter_window hsr hr,g.isOn_inter_nhds_iff hW]

/-- Each adjacent sector actually supplies a material side germ at a
nonzero point of the common ray. This uses a finite centered bank family
at that point and compares actual open material subsets. -/
public theorem exists_bankGerm_isOn_iff_adjacent_of_ray
    {s t : ℝ} (hs : 0 < s) (hsR : s ≤ B.radius) (ht : t ∈ Ioo 0 s)
    (i j : Fin m) {J : Type} [Finite J]
    (C : MaterialCenteredBankFamily A (rayPoint t i) J) :
    (∃ g : MaterialBankGerm A (rayPoint t i), g.IsOn (B.bank s j)) ↔
      i = j ∨ i = finRotate m j := by
  constructor
  · rintro ⟨g,hg⟩
    exact (B.ray_mem_closure_bank_iff hs hsR (Ioo_subset_Ioc_self ht) i j).mp
      (MaterialBankGerm.mem_closure_of_isOn hg)
  · intro hAdj
    classical
    let L := B.localBanks hs hsR
    have hY : rayPoint t i ∈ L.window := B.ray_mem_window ht i
    have hChoice (u : J) : ∃ v : Fin m, (MaterialBankGerm.ofBank C u).IsOn (B.bank s v) := by
      obtain ⟨v,hv,_⟩ := (MaterialBankGerm.ofBank C u).existsUnique_isOn_bank L hY
      exact ⟨v,hv⟩
    choose side hSide using hChoice
    have hEv : ∀ᶠ z in 𝓝 (rayPoint t i), ∀ u : J,
        z ∈ C.banks.bank u → z ∈ B.bank s (side u) :=
      eventually_all.mpr (fun u ↦ (MaterialBankGerm.isOn_ofBank_iff C u).mp (hSide u))
    have hCW : C.banks.window ∈ 𝓝 (rayPoint t i) :=
      C.banks.isOpen_window.mem_nhds C.banks.mem_window
    have hClose := (B.ray_mem_closure_bank_iff hs hsR (Ioo_subset_Ioc_self ht) i j).mpr hAdj
    obtain ⟨z,⟨hzW,hzSide⟩,hz⟩ := mem_closure_iff_nhds.mp hClose _ (inter_mem hCW hEv)
    have hzA : z ∈ A :=
      ((L.union_bank ▸ mem_iUnion.mpr ⟨j,hz⟩ : z ∈ L.window ∩ A)).2
    obtain ⟨u,hu⟩ := mem_iUnion.mp (C.banks.union_bank.symm ▸ (show z ∈ C.banks.window ∩ A from ⟨hzW,hzA⟩))
    have he : side u = j := by
      by_contra h
      exact disjoint_left.mp (L.disjoint_bank h) (hzSide u hu) hz
    exact ⟨MaterialBankGerm.ofBank C u,he ▸ hSide u⟩

end LeanGeometry.Ilmanen1995.MaterialSlitRadialBankBasis
