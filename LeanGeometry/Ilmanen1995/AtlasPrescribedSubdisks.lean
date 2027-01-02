module

public import LeanGeometry.Ilmanen1995.AtlasMovingComponentArea
public import LeanGeometry.Ilmanen1995.PrescribedSubdisk
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
import LeanGeometry.Ilmanen1995.IsolatedMaterialCut
import LeanGeometry.Ilmanen1995.SmoothRiemannianDiskCollar
import TauCeti.Analysis.Complex.Annulus.Basic
import Mathlib.Tactic.Linarith

/-! # Prescribed material disks on the atlas diagonal

Ilmanen (1995), §4, Theorem 1(iii), pp. 24–25. Over a compact set away
from the concentration set, fix one tail and one scale bound before
choosing the center or the annular embedding. A connected escape from
the outer half identifies which side to fill in the material slice.
-/

namespace LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData

open Filter Set MeasureTheory Metric TopologicalSpace
open ProperImmersedSurfaceSlice
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M]
    [IsManifold IP ∞ M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k_seq t_seq : ℕ → ℝ}
    {Λ : Measure E} {A : Set E} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C : ℝ} {B : ℝ → ℝ}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)

/-- The center lies in the prescribed annulus, so its whole image lies on
the selected component. The escape need only reach distance `2 * a` and
does not depend on the regular cut chosen in between. -/
public theorem exists_prescribed_subdisks
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k_seq t_seq S W (ν (-1)) Λ C B)
    {L ε : ℝ} (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ) :
    ∃ δ > 0, ∀ᶠ k in atTop,
      let X := S (D.diag k)
      ∀ x, X.position x ∈ K →
        let p := X.position x
        ∀ a > 0, 2 * a ≤ δ → ∀ ψ : ℂ → M,
          IsLocalDiffeomorphOn IC IP ∞ ψ collarAnnulus → InjOn ψ collarAnnulus →
          MapsTo ψ collarAnnulus (X.position ⁻¹' ball p a) → x ∈ ψ '' collarAnnulus →
          (∃ z : ℂ, (3 / 2 < ‖z‖ ∧ ‖z‖ < 9 / 4) ∧ ∃ Z : Set M, IsPreconnected Z ∧
            ψ z ∈ Z ∧ Disjoint Z (ψ '' sphere 0 (3 / 2)) ∧
            ∃ q ∈ Z, 2 * a ≤ dist (X.position q) p) →
          ∃ R : CollaredRegion M, R.ψ = ψ ∧ R.U ⊆ X.position ⁻¹' ball p (2 * a) ∧
            IsOpen (R.SigmaBar \ ψ '' sphere 0 (3 / 2)) ∧
            ∃ _hcw : TauCeti.FiniteCWType ↥R.SigmaBar, TauCeti.eulerChar ↥R.SigmaBar = 1 ∧
            ∃ Φ : Diffeomorph IP IP R.uOpen CollaredRegion.modelDisk ∞,
              ∀ (w : ℂ) (hw : 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4),
                (Φ ⟨R.ψ w, R.hψ_maps ⟨one_lt_two.trans_le hw.1, hw.2⟩⟩).val =
                  Complex.equivRealProdCLM w := by
  obtain ⟨ρ, hρ, δ, hδ, hev⟩ := D.exists_moving_component_annular_bounds h hsel hQ hd hε hK hKQ
  refine ⟨δ, hδ.1, ?_⟩
  filter_upwards [hev] with k hk
  intro X x hx p a ha ha' ψ hψ hi hball hxψ hext
  let U := connectedComponentIn (X.position ⁻¹' ball p (2 * ρ)) x
  have haδ : a * 2 ≤ δ := (mul_comm a 2).le.trans ha'
  have haρ := haδ.trans hδ.2
  obtain ⟨hm, hA, hE⟩ := hk x hx a ha haδ
  have hS : ContMDiff IP 𝓘(ℝ, E) ∞ X.position := (hsel.1.2.2.2.1 (D.diag k)).2.2.2.2.1
  obtain ⟨r, hr, hreg, ht, hcw⟩ := exists_regular_cut_in_ball_component hS x ha haρ hm hA hE
  obtain ⟨R, hR⟩ := exists_collaredRegion_in_ball_component hS x (ha.trans hr.1)
    (by linarith [hr.2] : r < 2 * ρ) hreg ht
  have : TauCeti.FiniteCWType ↥R.SigmaBar := hR.symm ▸ hcw
  have hχ : TauCeti.eulerChar ↥R.SigmaBar = 1 := by
    rw [← materialEulerCharacteristic_eq_eulerChar, hR]
    simpa only [Nat.cast_one] using ht.2.2.2.2.2.1
  obtain ⟨e, _⟩ := R.exists_diffeomorph_ball_plane_agreeing_on_outerCollar hχ
  have hc : IsPreconnected collarAnnulus := by
    have hconn := TauCeti.Complex.isPreconnected_ball_diff_closedBall zero_le_one (9 / 4)
    rw [TauCeti.Complex.ball_diff_closedBall_eq_preimage] at hconn
    exact hconn
  have hU : ψ '' collarAnnulus ⊆ U :=
    (hc.image ψ hψ.contMDiffOn.continuousOn).subset_connectedComponentIn hxψ
      (hball.image_subset.trans (preimage_mono (ball_subset_ball (by linarith : a ≤ 2 * ρ))))
  have hin : MapsTo ψ collarAnnulus R.SigmaBar := by
    rw [hR]
    exact fun _ hw ↦ ⟨hU (mem_image_of_mem ψ hw),
      closedBall_subset_closedBall hr.1.le (ball_subset_closedBall (hball hw))⟩
  have hout : R.SigmaBar ⊆ X.position ⁻¹' ball p (2 * a) := by
    rw [hR]
    exact inter_subset_right.trans (preimage_mono
      (closedBall_subset_ball (hr.2.trans_eq (mul_comm a 2))))
  obtain ⟨z, hz, Z, hZ, hzZ, hdisj, q, hq, hfar⟩ := hext
  obtain ⟨R', heq, hsub, ho, hcontract, hΦ⟩ := R.exists_prescribed_subdisk e hψ hi hin
    ⟨z, hz, Z, hZ, hzZ, hdisj, fun hsub ↦ hfar.not_gt (hout (hsub hq))⟩
  exact ⟨R', heq, hsub.trans hout, ho, inferInstance, TauCeti.eulerChar_of_contractibleSpace, hΦ⟩

/-- Use an open lift to transport a prescribed collar and a connected
escape set from the limit surface. The lift may vary with the slice.
A displacement less than `ζ` at each point costs at most `2 * ζ` in
both tests on distances from the center. -/
public theorem exists_prescribed_subdisks_of_lift
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k_seq t_seq S W (ν (-1)) Λ C B)
    {L ε : ℝ} (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ) :
    ∃ δ > 0, ∀ᶠ k in atTop,
      let X := S (D.diag k)
      ∀ (V : Opens D.atlas.manifold) (U : Opens M) (e : Diffeomorph IP IP V U ∞) (ζ : ℝ),
        (∀ v : V, dist (X.position (e v).val) (D.atlas.immersion v.val) < ζ) →
        ∀ x : V, X.position (e x).val ∈ K →
          let p := D.atlas.immersion x.val
          ∀ a > 0, 2 * a ≤ δ → ∀ φ : ℂ → V,
            IsLocalDiffeomorphOn IC IP ∞ φ collarAnnulus → InjOn φ collarAnnulus →
            (∀ w ∈ collarAnnulus, dist (D.atlas.immersion (φ w).val) p + 2 * ζ ≤ a) →
            x ∈ φ '' collarAnnulus →
            (∃ z : ℂ, (3 / 2 < ‖z‖ ∧ ‖z‖ < 9 / 4) ∧ ∃ Z : Set V, IsPreconnected Z ∧
              φ z ∈ Z ∧ Disjoint Z (φ '' sphere 0 (3 / 2)) ∧
              ∃ q ∈ Z, 2 * a + 2 * ζ ≤ dist (D.atlas.immersion q.val) p) →
            let ψ := fun w ↦ (e (φ w)).val
            ∃ R : CollaredRegion M, R.ψ = ψ ∧
              R.U ⊆ X.position ⁻¹' ball (X.position (e x).val) (2 * a) ∧
              IsOpen (R.SigmaBar \ ψ '' sphere 0 (3 / 2)) ∧
              ∃ _hcw : TauCeti.FiniteCWType ↥R.SigmaBar, TauCeti.eulerChar ↥R.SigmaBar = 1 ∧
              ∃ Φ : Diffeomorph IP IP R.uOpen CollaredRegion.modelDisk ∞,
                ∀ (w : ℂ) (hw : 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4),
                  (Φ ⟨R.ψ w, R.hψ_maps ⟨one_lt_two.trans_le hw.1, hw.2⟩⟩).val =
                    Complex.equivRealProdCLM w := by
  obtain ⟨δ, hδ, hev⟩ := D.exists_prescribed_subdisks h hsel hQ hd hε hK hKQ
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev] with k hk
  intro X V U e ζ he x hx p a ha ha' φ hφ hi hnear hxφ hext ψ
  let g : V → M := fun v ↦ (e v).val
  have hg : IsLocalDiffeomorph IP IP ∞ g := fun v ↦
    (e.isLocalDiffeomorph v).comp IP M (TauCeti.isLocalDiffeomorph_subtype_val _)
  have hgi : Function.Injective g := Subtype.val_injective.comp e.injective
  apply hk (e x).val hx a ha ha' (g ∘ φ) (fun w ↦ (hφ w).comp IP M (hg _))
    (fun _ hw _ hv heq ↦ hi hw hv (hgi heq))
  · intro w hw
    change dist (X.position (e (φ w)).val) (X.position (e x).val) < a
    refine (dist_triangle4_right _ _ (D.atlas.immersion (φ w).val) p).trans_lt ?_
    linarith only [hnear w hw, he (φ w), he x]
  · rw [Set.image_comp]
    exact mem_image_of_mem g hxφ
  obtain ⟨z, hz, Z, hZ, hzZ, hdZ, q, hq, hfar⟩ := hext
  refine ⟨z, hz, g '' Z, hZ.image g hg.contMDiff.continuous.continuousOn,
    mem_image_of_mem g hzZ, ?_, g q, mem_image_of_mem g hq, ?_⟩
  · rw [Set.image_comp]
    exact disjoint_image_of_injective hgi hdZ
  · change 2 * a ≤ dist (X.position (e q).val) (X.position (e x).val)
    have htri := dist_triangle4_left (X.position (e q).val) (X.position (e x).val)
      (D.atlas.immersion q.val) p
    linarith only [hfar, htri, he q, he x]

end LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData
