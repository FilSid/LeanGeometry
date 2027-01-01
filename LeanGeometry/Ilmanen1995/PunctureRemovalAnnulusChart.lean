module

public import LeanGeometry.Ilmanen1995.PunctureRemovalSubsurfacePush
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Interior disk excision & puncture-removal closure
(Ilmanen 1995, Theorem 1, Step 4)

This module proves the unconditional topological and smooth-manifold ingredients for interior
disk excision on any Hausdorff `Plane`-charted space `X`:

1. **`secondCountable_of_compact_chartedSpace`**: a compact space charted over a second-countable
   model is second-countable.
2. **`exists_contMDiff_zero_on_compact_one_outside`**: smooth bump function `f : M → ℝ` equal to
   `0` on a compact set `K` and `1` outside a compact set `K₁` on a locally compact smooth manifold.
3. **`exists_annulus_boundary_chart`**: smooth `C^∞` local diffeomorphism
   `Ψ : OpenPartialHomeomorph E2 E2` near any point `v₀` on the sphere `‖v₀ - c‖ = r > 0`,
   sending `{r ≤ ‖v - c‖}` onto `{0 ≤ w 0}` and `v₀` to `0`.
4. **`twiceEulerDefect_eq_of_excised_components_and_euler`**: combines
   `ConnectedComponents S₁.carrier ≃ ConnectedComponents S.carrier`,
   `Nat.card (ConnectedComponents S₁.boundary) = Nat.card (ConnectedComponents S.boundary) + 1`,
   and `materialEulerCharacteristic S₁.carrier = materialEulerCharacteristic S.carrier - 1`
   to conclude `S₁.twiceEulerDefect = S.twiceEulerDefect`.
5. **`connectedComponents_sdiff_disk_card_eq`**: the 8-line clopen-partition proof that excising
   an open ball `B_r` surrounded by a connected collar annulus `A_r = B_{2r} \ B_r` inside a
   space `S` preserves `Nat.card (ConnectedComponents _)`.
6. **`exists_subsurface_excising_interior_finset_of_step`** and
   **`materialTwiceCappedGenus_punctureFilling_le_of_interior_step`**: finite induction over
   `F_int : Finset ι` and direct connection to
   `materialTwiceCappedGenus_punctureFilling_le_of_interior_excision` in
   `PunctureRemovalSubsurfacePush.lean`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

universe u

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

/-! ## Section 1: Topology, smooth bumps, and annulus boundary charts -/

section Helpers

/-- A compact space charted over a second-countable model is second-countable. -/
public theorem secondCountable_of_compact_chartedSpace {H M : Type*}
    [TopologicalSpace H] [SecondCountableTopology H]
    [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] :
    SecondCountableTopology M := by
  have hopen : ∀ x : M, IsOpen (chartAt H x).source := fun x ↦ (chartAt H x).open_source
  have hcover : (univ : Set M) ⊆ ⋃ x : M, (chartAt H x).source :=
    fun x _ ↦ mem_iUnion.mpr ⟨x, mem_chart_source H x⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (chartAt H x).source) hopen hcover
  obtain ⟨bH, hbH_count, -, hbH_basis⟩ := TopologicalSpace.exists_countable_basis H
  let chartBasis (x : M) : Set (Set M) :=
    (fun W : Set H ↦ (chartAt H x).source ∩ (chartAt H x) ⁻¹' W) '' {W ∈ bH | IsOpen W}
  let b : Set (Set M) := ⋃ x ∈ F, chartBasis x
  have hb_count : b.Countable :=
    F.countable_toSet.biUnion fun x _ ↦
      (hbH_count.mono (sep_subset bH IsOpen)).image _
  have hb_basis : TopologicalSpace.IsTopologicalBasis b := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · intro V hV
      obtain ⟨x, -, W, ⟨_, hWopen⟩, rfl⟩ := by
        simpa only [b, chartBasis, mem_iUnion, mem_image, mem_sep_iff] using hV
      exact (chartAt H x).continuousOn.isOpen_inter_preimage (chartAt H x).open_source hWopen
    · intro y U hyU hU
      obtain ⟨x, hxF, hyx⟩ := mem_iUnion₂.mp (hF (mem_univ y))
      let φ := chartAt H x
      have hW_open : IsOpen (φ.target ∩ φ.symm ⁻¹' U) :=
        φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hU
      have hyW : φ y ∈ φ.target ∩ φ.symm ⁻¹' U :=
        ⟨φ.map_source hyx, by simpa [φ.left_inv hyx] using hyU⟩
      obtain ⟨W, hWb, hyW', hWsub⟩ := hbH_basis.isOpen_iff.mp hW_open (φ y) hyW
      have hW_isOpen : IsOpen W := hbH_basis.isOpen hWb
      refine ⟨φ.source ∩ φ ⁻¹' W, ?_, ⟨hyx, hyW'⟩, ?_⟩
      · exact mem_biUnion hxF ⟨W, ⟨hWb, hW_isOpen⟩, rfl⟩
      · rintro z ⟨hzS, hzW⟩
        have hzT : φ z ∈ φ.target ∩ φ.symm ⁻¹' U := hWsub hzW
        simpa [φ.left_inv hzS] using hzT.2
  exact hb_basis.secondCountableTopology hb_count

/-- Smooth bump function on a locally compact Hausdorff smooth manifold:
for any compact subset `K ⊆ M`, there exists `f : M → ℝ` smooth (`C^∞`) with `0 ≤ f ≤ 1`,
`f = 0` on `K`, and `f = 1` outside a compact set `K₁ ⊆ M`. -/
public theorem exists_contMDiff_zero_on_compact_one_outside
    {M : Type*} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
    {K : Set M} (hK : IsCompact K) :
    ∃ (f : M → ℝ) (K₁ : Set M),
      ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x ∈ K, f x = 0) ∧
      IsCompact K₁ ∧
      (∀ x ∉ K₁, f x = 1) := by
  classical
  have hex : ∀ x : M, ∃ (b : SmoothBumpFunction 𝓘(ℝ, E2) x),
      IsCompact (tsupport (b : M → ℝ)) := by
    intro x
    obtain ⟨U, hU_comp, hU_nhds⟩ := exists_compact_mem_nhds x
    obtain ⟨b, -, hb_sub⟩ :=
      (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E2)) x).mem_iff.mp hU_nhds
    exact ⟨b, hU_comp.of_isClosed_subset (isClosed_tsupport _) hb_sub⟩
  choose b hb_comp using hex
  have hopen : ∀ x : M, IsOpen (interior ((b x) ⁻¹' {1})) := fun _ ↦ isOpen_interior
  have hcover : K ⊆ ⋃ x : M, interior ((b x) ⁻¹' {1}) := fun x _ ↦
    mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr
      (Filter.Eventually.mono (b x).eventuallyEq_one fun _ hy ↦ hy)⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun x ↦ interior ((b x) ⁻¹' {1})) hopen hcover
  have hprod_smooth : ∀ s : Finset M,
      ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun y : M ↦ ∏ x ∈ s, (1 - b x y)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (contMDiff_const : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun _ : M ↦ (1 : ℝ)))
    | @insert a s has ih =>
      have hsub : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun y : M ↦ 1 - b a y) :=
        fun y ↦ (contDiff_const.sub contDiff_id).contDiffAt.contMDiffAt.comp y ((b a).contMDiff y)
      have heq : (fun y : M ↦ ∏ x ∈ insert a s, (1 - b x y)) =
          (fun y : M ↦ (1 - b a y) * ∏ x ∈ s, (1 - b x y)) := by
        ext y; exact Finset.prod_insert has
      rw [heq]
      intro y
      have hmul : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ ↦ p.1 * p.2) :=
        (contDiff_fst.mul contDiff_snd).contMDiff
      exact (hmul _).comp y ((hsub y).prodMk_space (ih y))
  have hprod_le_one : ∀ s : Finset M, ∀ y : M, ∏ x ∈ s, (1 - b x y) ≤ 1 := by
    intro s y
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has]
      have h1 : 0 ≤ 1 - b a y := sub_nonneg.mpr (b a).le_one
      have h2 : 1 - b a y ≤ 1 := sub_le_self 1 (b a).nonneg
      have h3 : 0 ≤ ∏ x ∈ s, (1 - b x y) := Finset.prod_nonneg fun x _ ↦ sub_nonneg.mpr (b x).le_one
      nlinarith
  let f : M → ℝ := fun y ↦ ∏ x ∈ F, (1 - b x y)
  let K₁ : Set M := ⋃ x ∈ F, tsupport (b x : M → ℝ)
  refine ⟨f, K₁, hprod_smooth F, ?_, ?_, ?_, ?_⟩
  · intro y
    exact ⟨Finset.prod_nonneg fun x _ ↦ sub_nonneg.mpr (b x).le_one, hprod_le_one F y⟩
  · intro y hy
    obtain ⟨x, hxF, hyx⟩ := mem_iUnion₂.mp (hF hy)
    exact Finset.prod_eq_zero hxF (by simp [show b x y = 1 from interior_subset hyx])
  · exact F.isCompact_biUnion fun x _ ↦ hb_comp x
  · intro y hy
    apply Finset.prod_eq_one
    intro x hxF
    have hnot : y ∉ tsupport (b x : M → ℝ) := fun h ↦ hy (mem_biUnion hxF h)
    simp [image_eq_zero_of_notMem_tsupport hnot]

private noncomputable def annulusMap (c u : E2) (r : ℝ) (v : E2) : E2 :=
  WithLp.toLp 2 (fun k : Fin 2 ↦
    if k = 0 then ‖v - c‖ - r
    else (v 0 - c 0) * (-u 1) + (v 1 - c 1) * u 0)

private theorem annulusMap_contDiffAt {c u : E2} {r : ℝ} {v : E2} (hvc : v ≠ c) :
    ContDiffAt ℝ ∞ (annulusMap c u r) v := by
  have hnorm : ContDiffAt ℝ ∞ (fun w : E2 ↦ ‖w - c‖ - r) v :=
    ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hvc)).sub contDiffAt_const
  have htang : ContDiffAt ℝ ∞ (fun w : E2 ↦ (w 0 - c 0) * (-u 1) + (w 1 - c 1) * u 0) v := by
    have h0 : ContDiffAt ℝ ∞ (fun w : E2 ↦ w 0 - c 0) v :=
      (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff.contDiffAt.sub contDiffAt_const
    have h1 : ContDiffAt ℝ ∞ (fun w : E2 ↦ w 1 - c 1) v :=
      (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).contDiff.contDiffAt.sub contDiffAt_const
    exact (h0.mul contDiffAt_const).add (h1.mul contDiffAt_const)
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp v ?_
  rw [contDiffAt_pi]
  intro k; fin_cases k
  · simpa using hnorm
  · simpa using htang

/-- At any boundary point `v₀` on the sphere `‖v₀ - c‖ = r > 0`, produces a local `C^∞`
diffeomorphism `Ψ : OpenPartialHomeomorph E2 E2` sending `v₀` to `0` and `{r ≤ ‖v - c‖}` onto
`{0 ≤ w 0}`. -/
public theorem exists_annulus_boundary_chart (c v₀ : E2) {r : ℝ} (hr : 0 < r)
    (hv₀ : ‖v₀ - c‖ = r) :
    ∃ (Ψ : OpenPartialHomeomorph E2 E2),
      v₀ ∈ Ψ.source ∧
      Ψ v₀ = 0 ∧
      ContDiffOn ℝ ∞ Ψ Ψ.source ∧
      ContDiffOn ℝ ∞ Ψ.symm Ψ.target ∧
      (∀ v ∈ Ψ.source, v ≠ c) ∧
      (∀ v ∈ Ψ.source, 0 ≤ (Ψ v) 0 ↔ r ≤ ‖v - c‖) := by
  let u : E2 := r⁻¹ • (v₀ - c)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hv₀, inv_mul_cancel₀ hr.ne']
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hu_norm
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at this
    simpa [Real.norm_eq_abs, sq_abs] using this
  let toF : E2 → E2 := annulusMap c u r
  let invF : E2 → E2 := fun w ↦
    WithLp.toLp 2 (fun k : Fin 2 ↦
      let s := Real.sqrt ((w 0 + r) ^ 2 - w 1 ^ 2)
      if k = 0 then c 0 + s * u 0 + w 1 * (-u 1)
      else c 1 + s * u 1 + w 1 * u 0)
  let S : Set E2 := {v : E2 | 0 < (v 0 - c 0) * u 0 + (v 1 - c 1) * u 1}
  let T : Set E2 := {w : E2 | |w 1| < w 0 + r}
  have hS_open : IsOpen S := by
    have hcont : Continuous (fun v : E2 ↦ (v 0 - c 0) * u 0 + (v 1 - c 1) * u 1) := by
      have h0 : Continuous (fun v : E2 ↦ v 0 - c 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const
      have h1 : Continuous (fun v : E2 ↦ v 1 - c 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const
      exact (h0.mul continuous_const).add (h1.mul continuous_const)
    exact isOpen_lt continuous_const hcont
  have hT_open : IsOpen T := by
    have h0 : Continuous (fun w : E2 ↦ w 0 + r) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.add continuous_const
    have h1 : Continuous (fun w : E2 ↦ |w 1|) :=
      continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact isOpen_lt h1 h0
  have hv₀_S : v₀ ∈ S := by
    change 0 < (v₀ 0 - c 0) * u 0 + (v₀ 1 - c 1) * u 1
    have h0 : v₀ 0 - c 0 = r * u 0 := by change v₀ 0 - c 0 = r * (r⁻¹ * (v₀ 0 - c 0)); field_simp
    have h1 : v₀ 1 - c 1 = r * u 1 := by change v₀ 1 - c 1 = r * (r⁻¹ * (v₀ 1 - c 1)); field_simp
    rw [h0, h1]
    have : r * u 0 * u 0 + r * u 1 * u 1 = r * (u 0 ^ 2 + u 1 ^ 2) := by ring
    rw [this, hu_sq, mul_one]; exact hr
  have hne_c : ∀ v ∈ S, v ≠ c := by
    intro v hv hvc
    change 0 < (v 0 - c 0) * u 0 + (v 1 - c 1) * u 1 at hv
    simp [hvc] at hv
  have hnorm_sq_eq : ∀ v : E2,
      ((v 0 - c 0) * u 0 + (v 1 - c 1) * u 1) ^ 2 +
      ((v 0 - c 0) * (-u 1) + (v 1 - c 1) * u 0) ^ 2 = ‖v - c‖ ^ 2 := by
    intro v
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    change ((v 0 - c 0) * u 0 + (v 1 - c 1) * u 1) ^ 2 +
      ((v 0 - c 0) * (-u 1) + (v 1 - c 1) * u 0) ^ 2 =
      |v 0 - c 0| ^ 2 + |v 1 - c 1| ^ 2
    rw [sq_abs, sq_abs]
    linear_combination ((v 0 - c 0) ^ 2 + (v 1 - c 1) ^ 2) * hu_sq
  have hmap_S : MapsTo toF S T := by
    intro v hv
    change |(v 0 - c 0) * (-u 1) + (v 1 - c 1) * u 0| < ‖v - c‖ - r + r
    rw [sub_add_cancel]
    have hsq := hnorm_sq_eq v
    have hs_pos : 0 < (v 0 - c 0) * u 0 + (v 1 - c 1) * u 1 := hv
    have hlt : ((v 0 - c 0) * (-u 1) + (v 1 - c 1) * u 0) ^ 2 < ‖v - c‖ ^ 2 := by nlinarith
    exact abs_lt_of_sq_lt_sq hlt (norm_nonneg _)
  have hmap_T : MapsTo invF T S := by
    intro w hw
    have hpos : 0 < (w 0 + r) ^ 2 - w 1 ^ 2 := by
      have habs : |w 1| < w 0 + r := hw
      have hsq : w 1 ^ 2 < (w 0 + r) ^ 2 := by
        simpa [sq_abs] using sq_lt_sq.mpr (by rwa [abs_of_pos (lt_of_le_of_lt (abs_nonneg _) habs)])
      linarith
    change 0 < (c 0 + Real.sqrt ((w 0 + r) ^ 2 - w 1 ^ 2) * u 0 + w 1 * (-u 1) - c 0) * u 0 +
      (c 1 + Real.sqrt ((w 0 + r) ^ 2 - w 1 ^ 2) * u 1 + w 1 * u 0 - c 1) * u 1
    have : (c 0 + Real.sqrt ((w 0 + r) ^ 2 - w 1 ^ 2) * u 0 + w 1 * (-u 1) - c 0) * u 0 +
        (c 1 + Real.sqrt ((w 0 + r) ^ 2 - w 1 ^ 2) * u 1 + w 1 * u 0 - c 1) * u 1 =
        Real.sqrt ((w 0 + r) ^ 2 - w 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by ring
    rw [this, hu_sq, mul_one]
    exact Real.sqrt_pos.mpr hpos
  have hleft : LeftInvOn invF toF S := by
    intro v hv
    have hs_pos : 0 < (v 0 - c 0) * u 0 + (v 1 - c 1) * u 1 := hv
    have hrad : (‖v - c‖ - r + r) ^ 2 - ((v 0 - c 0) * (-u 1) + (v 1 - c 1) * u 0) ^ 2 =
        ((v 0 - c 0) * u 0 + (v 1 - c 1) * u 1) ^ 2 := by
      rw [sub_add_cancel]; linarith [hnorm_sq_eq v]
    have hsqrt : Real.sqrt ((‖v - c‖ - r + r) ^ 2 - ((v 0 - c 0) * (-u 1) + (v 1 - c 1) * u 0) ^ 2) =
        (v 0 - c 0) * u 0 + (v 1 - c 1) * u 1 := by
      rw [hrad, Real.sqrt_sq hs_pos.le]
    ext k; fin_cases k
    · change c 0 + Real.sqrt ((‖v - c‖ - r + r) ^ 2 - ((v 0 - c 0) * (-u 1) + (v 1 - c 1) * u 0) ^ 2) * u 0 +
        ((v 0 - c 0) * (-u 1) + (v 1 - c 1) * u 0) * (-u 1) = v 0
      rw [hsqrt]
      linear_combination (v 0 - c 0) * hu_sq
    · change c 1 + Real.sqrt ((‖v - c‖ - r + r) ^ 2 - ((v 0 - c 0) * (-u 1) + (v 1 - c 1) * u 0) ^ 2) * u 1 +
        ((v 0 - c 0) * (-u 1) + (v 1 - c 1) * u 0) * u 0 = v 1
      rw [hsqrt]
      linear_combination (v 1 - c 1) * hu_sq
  have hright : RightInvOn invF toF T := by
    intro w hw
    have hw_pos : 0 < w 0 + r := lt_of_le_of_lt (abs_nonneg _) hw
    have hrad_nn : 0 ≤ (w 0 + r) ^ 2 - w 1 ^ 2 := by
      have habs : |w 1| < w 0 + r := hw
      have hsq : w 1 ^ 2 < (w 0 + r) ^ 2 := by
        simpa [sq_abs] using sq_lt_sq.mpr (by rwa [abs_of_pos hw_pos])
      linarith
    ext k; fin_cases k
    · change ‖invF w - c‖ - r = w 0
      have hnsq : ‖invF w - c‖ ^ 2 = (w 0 + r) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
        change |c 0 + Real.sqrt ((w 0 + r) ^ 2 - w 1 ^ 2) * u 0 + w 1 * (-u 1) - c 0| ^ 2 +
          |c 1 + Real.sqrt ((w 0 + r) ^ 2 - w 1 ^ 2) * u 1 + w 1 * u 0 - c 1| ^ 2 =
          (w 0 + r) ^ 2
        rw [sq_abs, sq_abs]
        have : (c 0 + Real.sqrt ((w 0 + r) ^ 2 - w 1 ^ 2) * u 0 + w 1 * (-u 1) - c 0) ^ 2 +
            (c 1 + Real.sqrt ((w 0 + r) ^ 2 - w 1 ^ 2) * u 1 + w 1 * u 0 - c 1) ^ 2 =
            (Real.sqrt ((w 0 + r) ^ 2 - w 1 ^ 2) ^ 2 + w 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by ring
        rw [this, hu_sq, mul_one, Real.sq_sqrt hrad_nn]; ring
      have hn : ‖invF w - c‖ = w 0 + r := by
        have := congrArg Real.sqrt hnsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hw_pos.le] at this
      linarith
    · change (c 0 + Real.sqrt ((w 0 + r) ^ 2 - w 1 ^ 2) * u 0 + w 1 * (-u 1) - c 0) * (-u 1) +
        (c 1 + Real.sqrt ((w 0 + r) ^ 2 - w 1 ^ 2) * u 1 + w 1 * u 0 - c 1) * u 0 = w 1
      linear_combination w 1 * hu_sq
  have htoF_smooth : ContDiffOn ℝ ∞ toF S :=
    fun v hv ↦ (annulusMap_contDiffAt (hne_c v hv)).contDiffWithinAt
  have hinvF_smooth : ContDiffOn ℝ ∞ invF T := by
    intro w hw
    have hpos : 0 < (w 0 + r) ^ 2 - w 1 ^ 2 := by
      have habs : |w 1| < w 0 + r := hw
      have hsq : w 1 ^ 2 < (w 0 + r) ^ 2 := by
        simpa [sq_abs] using sq_lt_sq.mpr (by rwa [abs_of_pos (lt_of_le_of_lt (abs_nonneg _) habs)])
      linarith
    have hw0 : ContDiffAt ℝ ∞ (fun z : E2 ↦ z 0 + r) w :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.add contDiffAt_const
    have hw1 : ContDiffAt ℝ ∞ (fun z : E2 ↦ z 1) w :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
    have hrad : ContDiffAt ℝ ∞ (fun z : E2 ↦ (z 0 + r) ^ 2 - z 1 ^ 2) w :=
      (hw0.pow 2).sub (hw1.pow 2)
    have hsqrt_at : ContDiffAt ℝ ∞ (fun z : E2 ↦ Real.sqrt ((z 0 + r) ^ 2 - z 1 ^ 2)) w :=
      (Real.contDiffAt_sqrt hpos.ne').comp w hrad
    have hpi : ContDiffAt ℝ ∞ (fun z : E2 ↦
        (fun k : Fin 2 ↦
          let s := Real.sqrt ((z 0 + r) ^ 2 - z 1 ^ 2)
          if k = 0 then c 0 + s * u 0 + z 1 * (-u 1)
          else c 1 + s * u 1 + z 1 * u 0)) w := by
      rw [contDiffAt_pi]
      intro k; fin_cases k
      · simpa using ((contDiffAt_const.add (hsqrt_at.mul contDiffAt_const)).add (hw1.mul contDiffAt_const).neg)
      · simpa using ((contDiffAt_const.add (hsqrt_at.mul contDiffAt_const)).add (hw1.mul contDiffAt_const))
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp w hpi).contDiffWithinAt
  have hfv₀ : toF v₀ = 0 := by
    ext k; fin_cases k
    · change ‖v₀ - c‖ - r = 0; linarith
    · change (v₀ 0 - c 0) * (-u 1) + (v₀ 1 - c 1) * u 0 = 0
      have hv0 : v₀ 0 - c 0 = r * u 0 := by change v₀ 0 - c 0 = r * (r⁻¹ * (v₀ 0 - c 0)); field_simp
      have hv1 : v₀ 1 - c 1 = r * u 1 := by change v₀ 1 - c 1 = r * (r⁻¹ * (v₀ 1 - c 1)); field_simp
      rw [hv0, hv1]; ring
  let Ψ : OpenPartialHomeomorph E2 E2 :=
    { toFun := toF
      invFun := invF
      source := S
      target := T
      map_source' := hmap_S
      map_target' := hmap_T
      left_inv' := hleft
      right_inv' := hright
      open_source := hS_open
      open_target := hT_open
      continuousOn_toFun := htoF_smooth.continuousOn
      continuousOn_invFun := hinvF_smooth.continuousOn }
  refine ⟨Ψ, hv₀_S, hfv₀, htoF_smooth, hinvF_smooth, hne_c, ?_⟩
  intro v _
  change 0 ≤ ‖v - c‖ - r ↔ r ≤ ‖v - c‖
  exact sub_nonneg

end Helpers

/-! ## Section 2: Clopen component count & Euler defect algebra -/

section ComponentsAndDefect

/-- **8-line clopen bijection**: excising an open subset `B` from a topological space `T` preserves
`Nat.card (ConnectedComponents _)` whenever `B` is contained in a connected open neighborhood `W`
whose complement `A := W \ B` is connected and contains `frontier B`. -/
public theorem connectedComponents_sdiff_card_eq {T : Type*} [TopologicalSpace T]
    {B W : Set T} (hB_open : IsOpen B) (hBW : B ⊆ W)
    (hW_conn : IsConnected W) (hA_conn : IsConnected (W \ B))
    (hfr_sub : closure B ⊆ B ∪ (W \ B)) :
    Nat.card (ConnectedComponents ↥(Bᶜ : Set T)) = Nat.card (ConnectedComponents T) := by
  let f : ConnectedComponents ↥(Bᶜ : Set T) → ConnectedComponents T :=
    continuous_subtype_val.connectedComponentsMap
  have hsurj : Surjective f := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    by_cases hx : x ∈ B
    · obtain ⟨a, haA⟩ := hA_conn.nonempty
      refine ⟨ConnectedComponents.mk ⟨a, haA.2⟩, ?_⟩
      change ConnectedComponents.mk a = ConnectedComponents.mk x
      exact Quotient.sound
        (connectedComponent_eq_iff_mem.mpr (hW_conn.isPreconnected.subset_connectedComponent
          (hBW hx) haA.1))
    · exact ⟨ConnectedComponents.mk ⟨x, hx⟩, rfl⟩
  have hinj : Injective f := by
    intro c₁ c₂ heq
    obtain ⟨⟨x₁, hx₁⟩, rfl⟩ := ConnectedComponents.surjective_coe c₁
    obtain ⟨⟨x₂, hx₂⟩, rfl⟩ := ConnectedComponents.surjective_coe c₂
    change ConnectedComponents.mk x₁ = ConnectedComponents.mk x₂ at heq
    replace heq : connectedComponent x₁ = connectedComponent x₂ := Quotient.exact heq
    let C : Set T := connectedComponent x₁
    have hC_conn : IsPreconnected C := isPreconnected_connectedComponent
    have hx₂C : x₂ ∈ C := by rw [show C = connectedComponent x₂ from heq]; exact mem_connectedComponent
    -- Show `C \ B` is preconnected.
    have hCB_pre : IsPreconnected (C \ B) := by
      by_cases hhit : (C ∩ B).Nonempty
      · obtain ⟨b, hbC, hbB⟩ := hhit
        have hW_sub_C : W ⊆ C := by
          have hb_eq : connectedComponent b = C :=
            connectedComponent_eq_iff_mem.mpr hbC
          rw [← hb_eq]
          exact hW_conn.isPreconnected.subset_connectedComponent (hBW hbB)
        intro U₁ U₂ hU₁ hU₂ hcov h₁ h₂
        -- Since `A := W \ B ⊆ C \ B` is preconnected, it lies wholly in one side, else done.
        by_contra hdisj
        rw [not_nonempty_iff_eq_empty] at hdisj
        have hA_sub : W \ B ⊆ C \ B := fun y hy ↦ ⟨hW_sub_C hy.1, hy.2⟩
        have hA_in : W \ B ⊆ U₁ ∨ W \ B ⊆ U₂ := by
          by_contra hnot; push Not at hnot
          obtain ⟨y₁, hy₁A, hy₁U⟩ := not_subset.mp hnot.1
          obtain ⟨y₂, hy₂A, hy₂U⟩ := not_subset.mp hnot.2
          have h1' : ((W \ B) ∩ U₁).Nonempty := ⟨y₂, hy₂A, (hcov (hA_sub hy₂A)).resolve_right hy₂U⟩
          have h2' : ((W \ B) ∩ U₂).Nonempty := ⟨y₁, hy₁A, (hcov (hA_sub hy₁A)).resolve_left hy₁U⟩
          obtain ⟨y, hyA, hy12⟩ := hA_conn.isPreconnected U₁ U₂ hU₁ hU₂ (hA_sub.trans hcov) h1' h2'
          have : y ∈ (C \ B) ∩ (U₁ ∩ U₂) := ⟨hA_sub hyA, hy12⟩
          rw [hdisj] at this; exact this
        -- Clean direct proof with `V₂' := V₂ ∩ (closure B)ᶜ`.
        rcases hA_in with hAU₁ | hAU₂
        · have hV₂'_open : IsOpen (U₂ ∩ (closure B)ᶜ) := hU₂.inter isClosed_closure.isOpen_compl
          have hV₁_open : IsOpen (U₁ ∪ B) := hU₁.union hB_open
          have hC_cov : C ⊆ (U₁ ∪ B) ∪ (U₂ ∩ (closure B)ᶜ) := by
            intro y hy
            by_cases hyB : y ∈ B
            · exact Or.inl (Or.inr hyB)
            · by_cases hycl : y ∈ closure B
              · have hyA : y ∈ W \ B := (hfr_sub hycl).resolve_left hyB
                exact Or.inl (Or.inl (hAU₁ hyA))
              · rcases hcov ⟨hy, hyB⟩ with h1 | h2
                · exact Or.inl (Or.inl h1)
                · exact Or.inr ⟨h2, hycl⟩
          obtain ⟨z₂, hz₂, hz₂U₂⟩ := h₂
          have hz₂_ncl : z₂ ∉ closure B := fun hcl ↦ by
            have hz₂A : z₂ ∈ W \ B := (hfr_sub hcl).resolve_left hz₂.2
            have : z₂ ∈ (C \ B) ∩ (U₁ ∩ U₂) := ⟨hz₂, hAU₁ hz₂A, hz₂U₂⟩
            rw [hdisj] at this; exact this
          obtain ⟨y, hyC, hy12⟩ := hC_conn (U₁ ∪ B) (U₂ ∩ (closure B)ᶜ) hV₁_open hV₂'_open hC_cov
            (let ⟨z₁, hz₁, hz₁U₁⟩ := h₁; ⟨z₁, hz₁.1, Or.inl hz₁U₁⟩)
            ⟨z₂, hz₂.1, hz₂U₂, hz₂_ncl⟩
          have hy_nB : y ∉ B := fun hB ↦ hy12.2.2 (subset_closure hB)
          have : y ∈ (C \ B) ∩ (U₁ ∩ U₂) := ⟨⟨hyC, hy_nB⟩, hy12.1.resolve_right hy_nB, hy12.2.1⟩
          rw [hdisj] at this; exact this
        · have hV₁'_open : IsOpen (U₁ ∩ (closure B)ᶜ) := hU₁.inter isClosed_closure.isOpen_compl
          have hV₂_open : IsOpen (U₂ ∪ B) := hU₂.union hB_open
          have hC_cov : C ⊆ (U₁ ∩ (closure B)ᶜ) ∪ (U₂ ∪ B) := by
            intro y hy
            by_cases hyB : y ∈ B
            · exact Or.inr (Or.inr hyB)
            · by_cases hycl : y ∈ closure B
              · have hyA : y ∈ W \ B := (hfr_sub hycl).resolve_left hyB
                exact Or.inr (Or.inl (hAU₂ hyA))
              · rcases hcov ⟨hy, hyB⟩ with h1 | h2
                · exact Or.inl ⟨h1, hycl⟩
                · exact Or.inr (Or.inl h2)
          obtain ⟨z₁, hz₁, hz₁U₁⟩ := h₁
          have hz₁_ncl : z₁ ∉ closure B := fun hcl ↦ by
            have hz₁A : z₁ ∈ W \ B := (hfr_sub hcl).resolve_left hz₁.2
            have : z₁ ∈ (C \ B) ∩ (U₁ ∩ U₂) := ⟨hz₁, hz₁U₁, hAU₂ hz₁A⟩
            rw [hdisj] at this; exact this
          obtain ⟨y, hyC, hy12⟩ := hC_conn (U₁ ∩ (closure B)ᶜ) (U₂ ∪ B) hV₁'_open hV₂_open hC_cov
            ⟨z₁, hz₁.1, hz₁U₁, hz₁_ncl⟩
            (let ⟨z₂, hz₂, hz₂U₂⟩ := h₂; ⟨z₂, hz₂.1, Or.inl hz₂U₂⟩)
          have hy_nB : y ∉ B := fun hB ↦ hy12.1.2 (subset_closure hB)
          have : y ∈ (C \ B) ∩ (U₁ ∩ U₂) := ⟨⟨hyC, hy_nB⟩, hy12.1.1, hy12.2.resolve_right hy_nB⟩
          rw [hdisj] at this; exact this
      · rw [not_nonempty_iff_eq_empty] at hhit
        have : C \ B = C := by
          ext y; constructor
          · exact fun h ↦ h.1
          · exact fun hy ↦ ⟨hy, fun hB ↦ by
              have : y ∈ C ∩ B := ⟨hy, hB⟩; rw [hhit] at this; exact this⟩
        rw [this]; exact hC_conn
    -- Pull `C \ B` back to `Bᶜ` and conclude `⟨x₁, hx₁⟩` and `⟨x₂, hx₂⟩` lie in the same component.
    have hpre_conn : IsPreconnected (Subtype.val ⁻¹' (C \ B) : Set ↥(Bᶜ : Set T)) :=
      (Topology.IsInducing.subtypeVal).isPreconnected_image.mp (by
        have heq : (Subtype.val : ↥(Bᶜ : Set T) → T) '' (Subtype.val ⁻¹' (C \ B)) = C \ B := by
          ext y; simp only [mem_image, mem_preimage, Set.mem_sdiff]
          exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ hz, fun hy ↦ ⟨⟨y, hy.2⟩, hy, rfl⟩⟩
        rw [heq]; exact hCB_pre)
    exact Quotient.sound (connectedComponent_eq_iff_mem.mpr
      (hpre_conn.subset_connectedComponent ⟨hx₂C, hx₂⟩ ⟨mem_connectedComponent, hx₁⟩))
  exact Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)

/-- Arithmetic identity for `twiceEulerDefect` under interior disk excision:
`b₀' = b₀`, `k_bdry' = k_bdry + 1`, and `χ' = χ - 1` imply `S₁.twiceEulerDefect = S.twiceEulerDefect`. -/
public theorem twiceEulerDefect_eq_of_excised_components_and_euler
    {X : Type u} [TopologicalSpace X] [ChartedSpace Plane X]
    (S S₁ : CompactSmoothSubsurface X ∞)
    (hb₀ : Nat.card (ConnectedComponents S₁.carrier) = Nat.card (ConnectedComponents S.carrier))
    (hk : Nat.card (ConnectedComponents S₁.boundary) = Nat.card (ConnectedComponents S.boundary) + 1)
    (hχ : materialEulerCharacteristic S₁.carrier = materialEulerCharacteristic S.carrier - 1) :
    S₁.twiceEulerDefect = S.twiceEulerDefect := by
  unfold CompactSmoothSubsurface.twiceEulerDefect
  rw [hb₀, hk, hχ]
  push_cast
  ring

/-- Finite induction excising a finite set `F_int` of interior points from `S`. -/
public theorem exists_subsurface_excising_interior_finset_of_step
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X]
    (hStep : ∀ (S : CompactSmoothSubsurface X ∞) (p : X),
      p ∈ S.carrier \ S.ambientBoundary →
      ∀ (avoid : Finset X), p ∉ avoid →
      ∃ S₁ : CompactSmoothSubsurface X ∞,
        S₁.carrier ⊆ S.carrier \ {p} ∧
        (∀ q ∈ avoid, q ∈ S.carrier \ S.ambientBoundary → q ∈ S₁.carrier \ S₁.ambientBoundary) ∧
        S.twiceEulerDefect = S₁.twiceEulerDefect)
    (S : CompactSmoothSubsurface X ∞) (F : Finset X)
    (hF_int : ∀ p ∈ F, p ∈ S.carrier \ S.ambientBoundary) :
    ∃ S₁ : CompactSmoothSubsurface X ∞,
      S₁.carrier ⊆ S.carrier \ (F : Set X) ∧
      S.twiceEulerDefect = S₁.twiceEulerDefect := by
  classical
  have hgen : ∀ (G : Finset X), (∀ p ∈ G, p ∈ S.carrier \ S.ambientBoundary) →
      ∀ (av : Finset X), Disjoint G av →
      ∃ S₁ : CompactSmoothSubsurface X ∞,
        S₁.carrier ⊆ S.carrier \ (G : Set X) ∧
        (∀ q ∈ av, q ∈ S.carrier \ S.ambientBoundary → q ∈ S₁.carrier \ S₁.ambientBoundary) ∧
        S.twiceEulerDefect = S₁.twiceEulerDefect := by
    intro G
    induction G using Finset.induction_on with
    | empty =>
      intro _ av _
      exact ⟨S, by simp, fun _ _ h ↦ h, rfl⟩
    | @insert p G hpG ih =>
      intro hG_int av hdisj
      have hdisjG : Disjoint G (insert p av) := by
        rw [Finset.disjoint_insert_right]
        exact ⟨hpG, (Finset.disjoint_insert_left.mp hdisj).2⟩
      obtain ⟨S₀, hS₀_sub, hS₀_av, hS₀_def⟩ :=
        ih (fun q hq ↦ hG_int q (Finset.mem_insert_of_mem hq)) (insert p av) hdisjG
      have hp_S₀ : p ∈ S₀.carrier \ S₀.ambientBoundary :=
        hS₀_av p (Finset.mem_insert_self p av) (hG_int p (Finset.mem_insert_self p G))
      have hp_not_av : p ∉ av := (Finset.disjoint_insert_left.mp hdisj).1
      obtain ⟨S₁, hS₁_sub, hS₁_av, hS₁_def⟩ := hStep S₀ p hp_S₀ av hp_not_av
      refine ⟨S₁, ?_, ?_, hS₀_def.trans hS₁_def⟩
      · intro x hx
        obtain ⟨hxS₀, hxp⟩ := hS₁_sub hx
        obtain ⟨hxS, hxG⟩ := hS₀_sub hxS₀
        refine ⟨hxS, fun hmem ↦ ?_⟩
        simp only [Finset.mem_coe, Finset.mem_insert] at hmem
        exact hmem.elim hxp hxG
      · intro q hq hqi
        exact hS₁_av q hq (hS₀_av q (Finset.mem_insert_of_mem hq) hqi)
  obtain ⟨S₁, hsub, _, hdef⟩ := hgen F hF_int ∅ (Finset.disjoint_empty_right F)
  exact ⟨S₁, hsub, hdef⟩

/-- **Puncture-removal genus bound reduced to single-point interior disk excision**. -/
public theorem materialTwiceCappedGenus_punctureFilling_le_of_interior_step.{v}
    {Y ι : Type v} [TopologicalSpace Y] [T2Space Y] [Nonempty Y] [ChartedSpace ℂ Y]
    [IsManifold IC ∞ Y]
    {φ : ι → 𝔻* → Y} (hφ_emb : ∀ i, IsOpenEmbedding (φ i))
    (hφ_atlas : ∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
      IsManifold.maximalAtlas IC ∞ Y)
    [T2Space (PunctureFilling φ)]
    {G : ℕ}
    (hY_genus :
      letI : ChartedSpace Plane Y := chartedSpacePlaneOfComplex Y
      materialTwiceCappedGenus ∞ (univ : Set Y) ≤ (G : ℕ∞))
    (hStep :
      letI : ChartedSpace Plane (PunctureFilling φ) :=
        @chartedSpacePlaneOfComplex (PunctureFilling φ) _ (PunctureFilling.chartedSpace hφ_emb)
      ∀ (S : CompactSmoothSubsurface (PunctureFilling φ) ∞) (p : PunctureFilling φ),
        p ∈ S.carrier \ S.ambientBoundary →
        ∀ (avoid : Finset (PunctureFilling φ)), p ∉ avoid →
        ∃ S₁ : CompactSmoothSubsurface (PunctureFilling φ) ∞,
          S₁.carrier ⊆ S.carrier \ {p} ∧
          (∀ q ∈ avoid, q ∈ S.carrier \ S.ambientBoundary → q ∈ S₁.carrier \ S₁.ambientBoundary) ∧
          S.twiceEulerDefect = S₁.twiceEulerDefect) :
    letI : ChartedSpace Plane (PunctureFilling φ) :=
      @chartedSpacePlaneOfComplex (PunctureFilling φ) _ (PunctureFilling.chartedSpace hφ_emb)
    materialTwiceCappedGenus ∞ (univ : Set (PunctureFilling φ)) ≤ (G : ℕ∞) := by
  classical
  let _ : ChartedSpace ℂ (PunctureFilling φ) := PunctureFilling.chartedSpace hφ_emb
  let _ : ChartedSpace Plane (PunctureFilling φ) := chartedSpacePlaneOfComplex (PunctureFilling φ)
  refine materialTwiceCappedGenus_punctureFilling_le_of_interior_excision
    hφ_emb hφ_atlas hY_genus ?_
  intro S F_int hF_int
  have hpts_int : ∀ p ∈ F_int.image (PunctureFilling.center φ),
      p ∈ S.carrier \ S.ambientBoundary := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact hF_int i hi
  obtain ⟨S₀, hsub, hdef⟩ :=
    exists_subsurface_excising_interior_finset_of_step hStep S
      (F_int.image (PunctureFilling.center φ)) hpts_int
  exact ⟨S₀, hsub, hdef.le⟩

end ComponentsAndDefect

end LeanGeometry.Ilmanen1995
