module

public import LeanGeometry.Ilmanen1995.AtlasMaterialLabels
public import LeanGeometry.Ilmanen1995.RegularCutCollar
public import LeanGeometry.Ilmanen1995.CollaredMaterialDiskGluing
import LeanGeometry.Ilmanen1995.RegularCutFiniteCW
import LeanGeometry.Ilmanen1995.SmoothRiemannianDiskCollar

/-! # Smooth disks about each sheet of a regular cut

Ilmanen (1995), §4, pp. 23–25. Count components on a fixed regular ball
before applying disk recognition. This allows coincident and crossing sheets.
The collars in this result are the collars of the selected sublevel. Their
agreement with any given exterior comparison is a separate requirement.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff Manifold
open ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- A neighborhood of the whole component admits disk coordinates extending
its outer collar. The conclusion holds for every multiplicity. -/
public theorem ProperImmersedSurfaceSlice.IsCoveringMaterialCut.exists_material_disk
    {S : ProperImmersedSurfaceSlice M E} {p : E} {a r : ℝ} {m : ℕ}
    (h : S.IsCoveringMaterialCut p a r m) (hS : ContMDiff IP 𝓘(ℝ, E) ∞ S.position)
    (c : ConnectedComponents ↥(S.position ⁻¹' closedBall p r)) :
    ∃ C : CollaredRegion M, C.SigmaBar = materialComponent c ∧
      ∃ e : Diffeomorph IP IP C.uOpen CollaredRegion.modelDisk ∞,
        ∀ (w : ℂ) (hw : 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4),
          (e ⟨C.ψ w, C.hψ_maps ⟨one_lt_two.trans_le hw.1, hw.2⟩⟩).val =
            Complex.equivRealProdCLM w := by
  obtain ⟨C, heq⟩ := h.exists_collaredRegion_materialComponent hS c
  have hcw : FiniteCWType ↥C.SigmaBar := heq.symm ▸ h.finiteCWType_materialComponent c
  have heuler : eulerChar ↥C.SigmaBar = 1 := by
    rw [← materialEulerCharacteristic_eq_eulerChar, heq]
    exact h.2.2.1.materialEulerCharacteristic_materialComponent c
  exact ⟨C, heq, C.exists_diffeomorph_ball_plane_agreeing_on_outerCollar heuler⟩

/-- The disk cores on the common diagonal are exactly the sheets over the
given regular point, intersected with the material closed ball. The labels
and chart indices are fixed before the scale or slice is chosen. -/
public theorem UnconditionalShrinkerAtlasData.exists_material_sheet_disks
    [Nonempty M] {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d L : ℝ} {B : ℝ → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ L B)
    {p : E} (hp : p ∈ (ν (-1)).support \ Q) {n : ℕ}
    (hθ : θ p = n) (hcuts : HasNestedMaterialCuts (S ∘ D.diag) p n) :
    ∃ i : ↥(D.atlas.immersion ⁻¹' {p}) → D.atlas.ι,
      (∀ q, q.val ∈ range (D.atlas.ιMap (i q))) ∧
      ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ j in atTop,
        ∃ r ∈ Ioo a (a * 2), (S (D.diag j)).IsCoveringMaterialCut p a r n ∧
        ∃ C : ↥(D.atlas.immersion ⁻¹' {p}) → CollaredRegion M,
          (∀ q, (C q).SigmaBar = D.compSet (i q) j ∩ (S (D.diag j)).position ⁻¹' closedBall p r) ∧
          (⋃ q, (C q).SigmaBar) = (S (D.diag j)).position ⁻¹' closedBall p r ∧
          Pairwise (Disjoint on fun q ↦ (C q).SigmaBar) ∧
          ∀ q, ∃ e : Diffeomorph IP IP (C q).uOpen CollaredRegion.modelDisk ∞,
            ∀ (w : ℂ) (hw : 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4),
              (e ⟨(C q).ψ w, (C q).hψ_maps ⟨one_lt_two.trans_le hw.1, hw.2⟩⟩).val =
                Complex.equivRealProdCLM w := by
  obtain ⟨i, hi, _, hev⟩ := D.exists_fiber_material_labels h hsel hp hθ hcuts
  refine ⟨i, fun q ↦ (hi q).1, ?_⟩
  filter_upwards [hev] with a ha
  filter_upwards [ha] with j hj
  obtain ⟨r, hr⟩ := hj.1
  obtain ⟨b, _, hb⟩ := hj.2 r hr
  choose C hC hD using fun q ↦ hr.exists_material_disk (hsel.1.2.2.2.1 (D.diag j)).2.2.2.2.1
    (b.symm q)
  refine ⟨r, hr.1, hr, C, fun q ↦ ?_, ?_, ?_, hD⟩
  · rw [hC, hb, b.apply_symm_apply]
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨q, hq⟩
      rw [hC, hb] at hq
      exact hq.2
    · intro hx
      let z : ↥((S (D.diag j)).position ⁻¹' closedBall p r) := ⟨x, hx⟩
      refine ⟨b (ConnectedComponents.mk z), ?_⟩
      rw [hC, b.symm_apply_apply]
      exact ⟨z, rfl, rfl⟩
  · intro q q' hne
    apply disjoint_left.mpr
    intro x hx hx'
    dsimp only at hx hx'
    rw [hC] at hx hx'
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨z', hz', hzz⟩ := hx'
    have heq : z' = z := Subtype.ext hzz
    subst z'
    exact hne (b.symm.injective (hz.symm.trans hz'))

end LeanGeometry.Ilmanen1995
