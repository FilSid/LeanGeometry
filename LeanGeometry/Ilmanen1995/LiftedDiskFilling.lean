module

public import LeanGeometry.Ilmanen1995.CollaredMaterialDiskGluing
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
import LeanGeometry.Ilmanen1995.GluingLiftedAnnuli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Filling lifted annuli by escape in the punctured exterior

Ilmanen (1995), §4, pp. 24–25. Work on one material slice and one large
open comparison region. Each lifted annulus is prescribed in a moving
material ball. A connected escape on the uncut surface yields an escape
avoiding all the closed model cores. Its lift selects the exterior side
of the prescribed annulus, without any disjointness hypothesis on the
material balls.
-/

namespace LeanGeometry.Ilmanen1995.CollaredRegion

open Function Metric Set TopologicalSpace TauCeti
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)

variable {ι M N E : Type*} [TopologicalSpace N] [PseudoMetricSpace E]
    {δ ζ ξ : ℝ} {W : Set N}

/-- The same two comparison balls give the escape conditions for filling
the prescribed disks and for gluing them to the exterior. -/
public theorem lifted_disk_escape_bounds (V : Opens N) (T : ι → Opens N)
    (Φ : N → M) (X : M → E) (G : N → E) (hG : Continuous G)
    (p : ι → E) (a : ι → ℝ) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) ξ)
    (hζ : ζ < ξ) (hξδ : 6 * ξ < δ)
    (hdist : ∀ y ∈ W, dist (X (Φ y)) (G y) < ζ)
    (hTsub : ∀ i, MapsTo G (T i) (closedBall (p i) ξ))
    (hlarge : ∀ y ∈ V, ∀ c, ¬ connectedComponentIn (V : Set N) y ⊆ G ⁻¹' closedBall c δ) :
    let K := fun i ↦ G ⁻¹' closedBall (p i) (3 * ξ)
    let K' := fun i ↦ G ⁻¹' closedBall (p i) (6 * ξ)
    (∀ i, K i ⊆ K' i) ∧
    (∀ i, ∀ y ∈ W, Φ y ∈ X ⁻¹' ball (p i) (2 * a i) → y ∈ K i) ∧
    (∀ i j, (closure (K i) ∩ T j).Nonempty → (T j : Set N) ⊆ K' i) ∧
    ∀ i, ∀ y ∈ V, ¬ connectedComponentIn (V : Set N) y ⊆ K' i := by
  intro K K'
  refine ⟨fun i ↦ preimage_mono (closedBall_subset_closedBall ?_), ?_, ?_, ?_⟩
  · linarith only [(ha i).1, (ha i).2]
  · intro i y hy h
    have h₁ := hdist y hy
    rw [dist_comm] at h₁
    apply mem_closedBall.mpr
    linarith only [dist_triangle (G y) (X (Φ y)) (p i), mem_ball.mp h, h₁, hζ, (ha i).2]
  · intro i j h
    obtain ⟨x, hx, hxT⟩ := h
    have hclosed : IsClosed (K i) := isClosed_closedBall.preimage hG
    rw [hclosed.closure_eq] at hx
    intro y hy
    have h₁ := mem_closedBall.mp (hTsub j hxT)
    rw [dist_comm] at h₁
    apply mem_closedBall.mpr
    linarith only [dist_triangle4 (G y) (p j) (G x) (p i), mem_closedBall.mp (hTsub j hy),
      h₁, mem_closedBall.mp hx, (ha i).1, (ha i).2]
  · exact fun i y hy h ↦ hlarge y hy (p i)
      (h.trans (preimage_mono (closedBall_subset_closedBall hξδ.le)))

variable [Finite ι] [T2Space N] [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace Plane M] [IsManifold IP ∞ M]
    {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    {J : ModelWithCorners ℝ F H} [ChartedSpace H N]

/-- Fill all prescribed lifted annuli on one slice. The hypothesis `hfill`
is the conclusion of `UnconditionalShrinkerAtlasData.exists_prescribed_subdisks`
at the chosen index. The common point of model radius `17 / 8` on each
annulus is both the center of its material ball and the start of the escape. -/
public theorem exists_lifted_disk_filling (V : Opens N) (T : ι → Opens N)
    (e : ι → OpenPartialHomeomorph N ℂ)
    (hs : ∀ i, (e i).source = T i) (ht : ∀ i, (e i).target = ball 0 (9 / 4))
    (hT : Pairwise (Disjoint on fun i ↦ (T i : Set N))) (hTV : ∀ i, T i ≤ V)
    (he : ∀ i, IsLocalDiffeomorphOn IC J ∞ (e i).symm collarAnnulus)
    (hi : ∀ i, InjOn (e i).symm collarAnnulus)
    (Φ : N → M) (hloc : IsLocalDiffeomorphOn J IP ∞ Φ W) (hinj : InjOn Φ W)
    (hBW : (V : Set N) \ ⋃ i, (e i).symm '' closedBall 0 2 ⊆ W)
    (hann : ∀ i, (e i).symm '' collarAnnulus ⊆ W)
    (X : M → E) (G : N → E) (hG : Continuous G)
    (p : ι → E) (hp : ∀ i, p i = X (Φ ((e i).symm (17 / 8))))
    (a : ι → ℝ) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) ξ)
    (hζ : ζ < ξ) (hξδ : 6 * ξ < δ)
    (hdist : ∀ y ∈ W, dist (X (Φ y)) (G y) < ζ)
    (hTsub : ∀ i, MapsTo G (T i) (closedBall (p i) ξ))
    (hlarge : ∀ y ∈ V, ∀ c, ¬ connectedComponentIn (V : Set N) y ⊆ G ⁻¹' closedBall c δ)
    {K : Set E} {δ₀ : ℝ} (hK : ∀ i, p i ∈ K) (haδ : ∀ i, 2 * a i ≤ δ₀)
    (hball : ∀ i, MapsTo (Φ ∘ (e i).symm) collarAnnulus (X ⁻¹' ball (p i) (a i)))
    (hfill : ∀ x, X x ∈ K →
      let q := X x
      ∀ b > 0, 2 * b ≤ δ₀ → ∀ ψ : ℂ → M,
        IsLocalDiffeomorphOn IC IP ∞ ψ collarAnnulus → InjOn ψ collarAnnulus →
        MapsTo ψ collarAnnulus (X ⁻¹' ball q b) → x ∈ ψ '' collarAnnulus →
        (∃ z : ℂ, (3 / 2 < ‖z‖ ∧ ‖z‖ < 9 / 4) ∧ ∃ Z : Set M, IsPreconnected Z ∧
          ψ z ∈ Z ∧ Disjoint Z (ψ '' sphere 0 (3 / 2)) ∧
          ∃ y ∈ Z, 2 * b ≤ dist (X y) q) →
        ∃ R : CollaredRegion M, R.ψ = ψ ∧ R.U ⊆ X ⁻¹' ball q (2 * b) ∧
          IsOpen (R.SigmaBar \ ψ '' sphere 0 (3 / 2)) ∧
          ∃ _hcw : FiniteCWType ↥R.SigmaBar, eulerChar ↥R.SigmaBar = 1 ∧
          ∃ d : Diffeomorph IP IP R.uOpen modelDisk ∞,
            ∀ (w : ℂ) (hw : 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4),
              (d ⟨R.ψ w, R.hψ_maps ⟨one_lt_two.trans_le hw.1, hw.2⟩⟩).val =
                Complex.equivRealProdCLM w) :
    ∃ C : ι → CollaredRegion M, (∀ i, (C i).ψ = Φ ∘ (e i).symm) ∧
      (∀ i, (C i).U ⊆ X ⁻¹' ball (p i) (2 * a i)) ∧
      ∃ _hcw : ∀ i, FiniteCWType ↥(C i).SigmaBar, ∀ i, eulerChar ↥(C i).SigmaBar = 1 := by
  obtain ⟨hle, hmap, hsmall, hesc⟩ := lifted_disk_escape_bounds V T Φ X G hG p a ha hζ hξδ
    hdist hTsub hlarge
  let D := fun i ↦ (e i).symm '' closedBall 0 2
  have hdom (i : ι) : closedBall 0 2 ⊆ (e i).target := by
    rw [ht]
    exact closedBall_subset_ball (by norm_num)
  have hD (i : ι) : D i ⊆ T i := by
    rw [← hs]
    exact (image_mono (hdom i)).trans (e i).symm.mapsTo.image_subset
  have hpair : Pairwise (Disjoint on D) := fun i j hij ↦ (hT hij).mono (hD i) (hD j)
  let z : ℂ := 17 / 8
  have hz : ‖z‖ = 17 / 8 := by norm_num [z, norm_div]
  have hzc : z ∈ collarAnnulus := ⟨by rw [hz]; norm_num, by rw [hz]; norm_num⟩
  have hsingle (i : ι) : ∃ R : CollaredRegion M, R.ψ = Φ ∘ (e i).symm ∧
      R.U ⊆ X ⁻¹' ball (p i) (2 * a i) ∧
      ∃ _hcw : FiniteCWType ↥R.SigmaBar, eulerChar ↥R.SigmaBar = 1 := by
    let y := (e i).symm z
    let ψ := Φ ∘ (e i).symm
    have hy : z ∈ (e i).target := by rw [ht]; exact mem_ball_zero_iff.mpr hzc.2
    have hyT : y ∈ T i := (hs i).subset ((e i).map_target hy)
    have hyV := hTV i hyT
    have hmiss : y ∉ ⋃ j, D j := by
      intro h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      by_cases hij : i = j
      · subst j
        obtain ⟨w, hw, heq⟩ := hj
        have hwz : w = z := (e i).symm.injOn (hdom i hw) hy heq
        have h₂ := mem_closedBall_zero_iff.mp hw
        rw [hwz, hz] at h₂
        norm_num at h₂
      exact disjoint_left.mp (hT hij) hyT (hD j hj)
    obtain ⟨Z, hZ, hyZ, hZB, hn⟩ := exists_preconnected_disk_exterior_escape e ht
      V.isOpen isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      (hle i) (hesc i y hyV) hpair (fun j _ ↦ (hD j).trans (hTV j))
      (fun j _ hhit ↦ (hD j).trans (hsmall i j
        (hhit.mono (inter_subset_inter_right _ (hD j)))))
      (x := y) ⟨mem_connectedComponentIn hyV, hmiss⟩
    have hZW := hZB.trans hBW
    have hmem {w : ℂ} (hw : w ∈ collarAnnulus) : (e i).symm w ∈ W :=
      hann i (mem_image_of_mem _ hw)
    have hψ : IsLocalDiffeomorphOn IC IP ∞ ψ collarAnnulus :=
      fun w ↦ (he i w).comp IP M (hloc ⟨_, hmem w.property⟩)
    have hψi : InjOn ψ collarAnnulus :=
      fun _ hw _ hv heq ↦ hi i hw hv (hinj (hmem hw) (hmem hv) heq)
    have hd : Disjoint (Φ '' Z) (ψ '' sphere 0 (3 / 2)) := by
      apply disjoint_left.mpr
      rintro _ ⟨u, hu, rfl⟩ ⟨w, hw, heq⟩
      have hw' := mem_sphere_zero_iff_norm.mp hw
      have hwc : w ∈ collarAnnulus := ⟨by rw [hw']; norm_num, by rw [hw']; norm_num⟩
      have huw := hinj (hmem hwc) (hZW hu) heq
      exact (hZB hu).2 (mem_iUnion.mpr ⟨i, w, mem_closedBall_zero_iff.mpr
        (by rw [hw']; norm_num), huw⟩)
    obtain ⟨v, hv, hv'⟩ := not_subset.mp hn
    have hfar : 2 * a i ≤ dist (X (Φ v)) (p i) :=
      le_of_not_gt fun h ↦ hv' (hmap i v (hZW hv) h)
    have heq : X (Φ y) = p i := (hp i).symm
    have hf := hfill (Φ y) (heq.symm ▸ hK i) (a i) (ha i).1 (haδ i) ψ hψ hψi
    rw [heq] at hf
    obtain ⟨R, hR, hu, _, hc, hχ, _⟩ := hf (hball i) (mem_image_of_mem ψ hzc)
      ⟨z, ⟨by rw [hz]; norm_num, hzc.2⟩, Φ '' Z,
        hZ.image Φ (hloc.contMDiffOn.continuousOn.mono hZW), mem_image_of_mem Φ hyZ,
        hd, Φ v, mem_image_of_mem Φ hv, hfar⟩
    exact ⟨R, hR, hu, hc, hχ⟩
  choose C hψ hU hcw hχ using hsingle
  exact ⟨C, hψ, hU, hcw, hχ⟩

/-- Extend the lift over all the closed model cores. The diffeomorphism
agrees with the lift on the exterior and maps each open chart into its
own material ball. Its image is an open subset of the material surface. -/
public theorem exists_glued_lifted_disk_filling (V : Opens N) (T : ι → Opens N)
    (k : ∀ i, Diffeomorph J IP (T i) modelDisk ∞)
    (e : ι → OpenPartialHomeomorph N ℂ)
    (hs : ∀ i, (e i).source = T i) (ht : ∀ i, (e i).target = ball 0 (9 / 4))
    (he : ∀ i (x : T i), e i x.val = Complex.equivRealProdCLM.symm (k i x).val)
    (hT : Pairwise (Disjoint on fun i ↦ (T i : Set N))) (hTV : ∀ i, T i ≤ V)
    (he' : ∀ i, IsLocalDiffeomorphOn IC J ∞ (e i).symm collarAnnulus)
    (hi : ∀ i, InjOn (e i).symm collarAnnulus)
    (Φ : N → M) (hloc : IsLocalDiffeomorphOn J IP ∞ Φ W) (hinj : InjOn Φ W)
    (hBW : (V : Set N) \ ⋃ i, (e i).symm '' closedBall 0 2 ⊆ W)
    (hann : ∀ i, (e i).symm '' collarAnnulus ⊆ W)
    (X : M → E) (G : N → E) (hG : Continuous G)
    (p : ι → E) (hp : ∀ i, p i = X (Φ ((e i).symm (17 / 8))))
    (a : ι → ℝ) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) ξ)
    (hζ : ζ < ξ) (hξδ : 6 * ξ < δ)
    (hdist : ∀ y ∈ W, dist (X (Φ y)) (G y) < ζ)
    (hTsub : ∀ i, MapsTo G (T i) (closedBall (p i) ξ))
    (hlarge : ∀ y ∈ V, ∀ c, ¬ connectedComponentIn (V : Set N) y ⊆ G ⁻¹' closedBall c δ)
    {K : Set E} {δ₀ : ℝ} (hK : ∀ i, p i ∈ K) (haδ : ∀ i, 2 * a i ≤ δ₀)
    (hball : ∀ i, MapsTo (Φ ∘ (e i).symm) collarAnnulus (X ⁻¹' ball (p i) (a i)))
    (hfill : ∀ x, X x ∈ K →
      let q := X x
      ∀ b > 0, 2 * b ≤ δ₀ → ∀ ψ : ℂ → M,
        IsLocalDiffeomorphOn IC IP ∞ ψ collarAnnulus → InjOn ψ collarAnnulus →
        MapsTo ψ collarAnnulus (X ⁻¹' ball q b) → x ∈ ψ '' collarAnnulus →
        (∃ z : ℂ, (3 / 2 < ‖z‖ ∧ ‖z‖ < 9 / 4) ∧ ∃ Z : Set M, IsPreconnected Z ∧
          ψ z ∈ Z ∧ Disjoint Z (ψ '' sphere 0 (3 / 2)) ∧
          ∃ y ∈ Z, 2 * b ≤ dist (X y) q) →
        ∃ R : CollaredRegion M, R.ψ = ψ ∧ R.U ⊆ X ⁻¹' ball q (2 * b) ∧
          IsOpen (R.SigmaBar \ ψ '' sphere 0 (3 / 2)) ∧
          ∃ _hcw : FiniteCWType ↥R.SigmaBar, eulerChar ↥R.SigmaBar = 1 ∧
          ∃ d : Diffeomorph IP IP R.uOpen modelDisk ∞,
            ∀ (w : ℂ) (hw : 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4),
              (d ⟨R.ψ w, R.hψ_maps ⟨one_lt_two.trans_le hw.1, hw.2⟩⟩).val =
                Complex.equivRealProdCLM w) :
    let B := (V : Set N) \ ⋃ i, (e i).symm '' closedBall 0 2
    ∃ (U : Opens M) (d : Diffeomorph J IP V U ∞),
      (∀ y : V, y.val ∈ B → (d y).val = Φ y.val) ∧
      ∀ i (y : V), y.val ∈ T i → X (d y).val ∈ ball (p i) (2 * a i) := by
  obtain ⟨R, hψ, hU, hcw, hχ⟩ := exists_lifted_disk_filling V T e hs ht hT hTV he' hi
    Φ hloc hinj hBW hann X G hG p hp a ha hζ hξδ hdist hTsub hlarge hK haδ hball hfill
  obtain ⟨hle, hmap, hsmall, hesc⟩ := lifted_disk_escape_bounds V T Φ X G hG p a ha hζ hξδ
    hdist hTsub hlarge
  obtain ⟨_, U, _, d, hd, _, _, hcontrol⟩ := exists_diffeomorph_of_lifted_annuli
    V R hχ T k e hs ht he hT hTV Φ hloc hinj hBW hann (fun i _ _ ↦ congrFun (hψ i) _) hU
    hle hmap hsmall (fun i y hy _ ↦ hesc i y hy)
  exact ⟨U, d, hd, hcontrol⟩

end LeanGeometry.Ilmanen1995.CollaredRegion
