module

public import LeanGeometry.Ilmanen1995.AtlasEndComparison
public import LeanGeometry.Ilmanen1995.ExcisedSeamSequence
public import LeanGeometry.Ilmanen1995.AtlasCompactSubsurface
public import LeanGeometry.Ilmanen1995.AtlasGenusUnconditionalBound
import Mathlib.Tactic.Linarith

/-! # A common sequence of normal lifts and transverse excisions

Ilmanen (1995), §4, pp. 23–25. Work on a compact band before fixing any
of its boundary radii. The lift is defined over the band off ambient balls
of arbitrarily small total diameter. Choosing the exact regular radii last
puts every active cut sphere in its domain. The open material image of this
map has yet to be compared to the entire cut with the specified radii.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M : Type} {E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C L : ℝ} {B : ℝ → ℝ} {Q : Set E} {ε : ℝ}

/-- The *whole* outer sphere and each active inner sphere are in the
part of the closed band left over after removing the obstacles. -/
public theorem ExcisedSliceBuffer.spheres_subset_of_seamFree
    {N X Y J : Type*} [NormedAddCommGroup N] [InnerProductSpace ℝ N]
    [TopologicalSpace X] [ChartedSpace Plane X] [TopologicalSpace Y] [ChartedSpace Plane Y]
    {Q Z : Set N} {cap r : N → ℝ} {a b δ R : ℝ} (H : ExcisedSliceBuffer Q cap Z a b δ)
    (hR : R ∈ Ioo a b) (hr : ∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ)
    {f : X → N} {g : Y → N} {u : Finset J} {c : J → N} {s : J → ℝ}
    (ho : IsRegularSeamFreeSphere f g u c s 0 R)
    (hi : ∀ q ∈ Z, IsRegularSeamFreeSphere f g u c s q (r q)) :
    sphere 0 R ∪ (⋃ q ∈ Z, sphere q (r q)) ⊆
      (closedBall 0 b \ ⋃ q ∈ Z, ball q (δ / 2)) \ ⋃ i ∈ u, closedBall (c i) (s i) := by
  have hsmall (q) : ball (q : N) (δ / 2) ⊆ closedBall q (4 * δ) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [H.width_pos]))
  rintro x (hx | hx)
  · refine ⟨⟨mem_closedBall.mpr ((mem_sphere.mp hx).le.trans hR.2.le), ?_⟩, ?_⟩
    · intro hm
      obtain ⟨q, hq, h⟩ := mem_iUnion₂.mp hm
      exact hR.1.not_ge ((mem_sphere.mp hx) ▸ (mem_ball.mp (H.inside q hq (hsmall q h))).le)
    · intro hm
      obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp hm
      exact disjoint_left.mp (ho.disjoint i hi) hx h
  · obtain ⟨q, hq, h⟩ := mem_iUnion₂.mp hx
    have hd := hr q (H.subset hq)
    have hxq : x ∈ closedBall q (4 * δ) :=
      mem_closedBall.mpr ((mem_sphere.mp h).le.trans (by linarith [hd.2, H.width_pos]))
    refine ⟨⟨ball_subset_closedBall (ball_subset_ball H.lt.le (H.inside q hq hxq)), ?_⟩, ?_⟩
    · intro hm
      obtain ⟨p, hp, h'⟩ := mem_iUnion₂.mp hm
      by_cases he : q = p
      · subst p
        exact hd.1.not_ge ((mem_sphere.mp h) ▸ (mem_ball.mp h').le)
      exact disjoint_left.mp (H.disjoint hq hp he) hxq (hsmall p h')
    · intro hm
      obtain ⟨i, hu, h'⟩ := mem_iUnion₂.mp hm
      exact disjoint_left.mp ((hi q hq).disjoint i hu) h h'

namespace UnconditionalShrinkerAtlasData

variable (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)

/-- One lift at the actual index of the atlas diagonal. The inverse
is a normal projection, and labels distinguish sheets even at crossings. -/
@[expose] public def HasNormalLift (I : Finset D.atlas.ι) (j : ℕ) (K : Set E) (ζ : ℝ) : Prop :=
  ∃ (V : Opens D.atlas.manifold) (U : Opens M) (e : Diffeomorph IP IP V U ∞),
    D.atlas.immersion ⁻¹' K ⊆ V ∧
    (∀ y : V, dist ((S (D.diag j)).position (e y).val) (D.atlas.immersion y.val) < ζ ∧
      ∃ i ∈ I, y.val ∈ range (D.atlas.ιMap i) ∧ (e y).val ∈ D.compSet i j) ∧
    ∀ z : U, (S (D.diag j)).position z.val - D.atlas.immersion (e.symm z).val ∈
      TauCeti.normalSubspace IP D.atlas.immersion (e.symm z).val

/-- One choice of finite labels suffices on the whole tail over a compact
set off the concentration points. The budgets are independent. -/
public theorem eventually_hasNormalLift
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ) {ζ η : ℝ} (hζ : 0 < ζ) (hη : 0 < η) :
    ∃ I : Finset D.atlas.ι, ∀ᶠ j in atTop, ∃ (u : Finset ℕ) (c : ℕ → E) (s : ℕ → ℝ),
      (∀ i ∈ u, 0 ≤ s i) ∧ (∑ i ∈ u, 2 * s i < η) ∧
      D.HasNormalLift I j (K \ ⋃ i ∈ u, closedBall (c i) (s i)) ζ := by
  obtain ⟨_, _, J, _, P, hp, _, _, hJ, _, hs⟩ :=
    D.exists_compactSubsurface_preimage hQ hε hK hKQ 0
  obtain ⟨I, hI⟩ := D.eventually_exists_subsurface_lift hsel J P hJ hs hζ hη
  refine ⟨I, ?_⟩
  filter_upwards [hI] with j hj
  obtain ⟨_, V, Φ, hV, _, _, _, _, _, u, c, s, hs, hsum, hsub, hctl, ho, e, he, hn⟩ := hj
  refine ⟨u, c, s, hs, hsum, ⟨V, hV⟩, ⟨Φ '' V, ho⟩, e, ?_, ?_, hn⟩
  · intro x hx
    exact hsub ⟨interior_subset (hp hx.1), hx.2⟩
  · intro x
    rw [he]
    exact hctl x.val x.property

/-- Select one subsequence and common radii for the lifts, the material cuts
and the limit-side puncture removal. Both the normal displacement and the
total diameter can be required to decay at any prescribed positive rate. -/
public theorem exists_normal_lifts_and_excisions
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    {ζ η : ℕ → ℝ} (hζ : ∀ n, 0 < ζ n) (hη : ∀ n, 0 < η n) :
    ∃ (j : ℕ → ℕ) (cap : E → ℝ) (R : ℕ → ℝ) (r : ℕ → E → ℝ)
      (P : ℕ → CompactSmoothSubsurface M ∞), StrictMono j ∧
      IsExcisedMaterialSequence Q cap (fun n ↦ (S (D.diag (j n))).position)
        D.atlas.immersion R r P ∧
      ∀ n, ∃ (Z : Set E) (a b δ : ℝ) (u : Finset ℕ) (c : ℕ → E) (s : ℕ → ℝ) (I : Finset D.atlas.ι),
        ExcisedSliceBuffer Q cap Z a b δ ∧ R n ∈ Ioo a b ∧
        (∀ q ∈ Q, r n q ∈ Ioo (δ / 2) δ) ∧
        (∀ i ∈ u, 0 ≤ s i) ∧ (∑ i ∈ u, 2 * s i < η n) ∧
        D.HasNormalLift I (j n)
          ((closedBall 0 b \ ⋃ q ∈ Z, ball q (δ / 2)) \ ⋃ i ∈ u, closedBall (c i) (s i)) (ζ n) ∧
        IsRegularSeamFreeSphere (S (D.diag (j n))).position D.atlas.immersion u c s 0 (R n) ∧
        (∀ q ∈ Z, IsRegularSeamFreeSphere (S (D.diag (j n))).position D.atlas.immersion
          u c s q (r n q)) ∧
        ∃ V U : Opens D.atlas.manifold,
          (V : Set _) = D.atlas.immersion ⁻¹' (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q)) ∧
          (U : Set _) = D.atlas.immersion ⁻¹' (ball 0 (R n) \ Q) ∧
          Nonempty (Diffeomorph IP IP V U ∞) := by
  obtain ⟨cap, hcap, hcomp⟩ := D.exists_end_comparison h hsel hQ
  let H := fun (n j : ℕ) (Z : Set E) (_a b δ : ℝ) (u : Finset ℕ) (c : ℕ → E) (s : ℕ → ℝ) ↦
    (∑ i ∈ u, 2 * s i < η n) ∧ ∃ I, D.HasNormalLift I j
      ((closedBall 0 b \ ⋃ q ∈ Z, ball q (δ / 2)) \ ⋃ i ∈ u, closedBall (c i) (s i)) (ζ n)
  have hseam (n : ℕ) (Z : Set E) (a b δ : ℝ) (Hbuf : ExcisedSliceBuffer Q cap Z a b δ) :
      ∃ᶠ j in atTop, ∃ u c s, H n j Z a b δ u c s ∧
        (∀ i ∈ u, 0 ≤ s i) ∧ ∑ i ∈ u, 2 * s i < min (b - a) (δ / 2) := by
    have hcenters := Hbuf.inter_closedBall_eq (right_mem_Icc.mpr Hbuf.lt.le)
    obtain ⟨hK, hKQ, _⟩ := D.exists_compactSubsurface_shell hQ hε Hbuf.width_pos hcenters.subset 0
    obtain ⟨I, hev⟩ := D.eventually_hasNormalLift hsel hQ hε hK hKQ (hζ n)
      (lt_min (hη n) (lt_min (sub_pos.mpr Hbuf.lt) (half_pos Hbuf.width_pos)))
    apply Eventually.frequently
    filter_upwards [hev] with j hj
    obtain ⟨u, c, s, hs, hsmall, hlift⟩ := hj
    exact ⟨u, c, s, ⟨(lt_min_iff.mp hsmall).1, I, hlift⟩, hs, (lt_min_iff.mp hsmall).2⟩
  obtain ⟨j, hj, R, r, P, hseq, hdata⟩ := exists_excisedSeamSequence
    (F := fun n ↦ (S (D.diag n)).position)
    (fun R hR ↦ (hQ.2.2.2.2.2.1 R hR).1) hQ.2.2.2.1 hcap
    (fun n ↦ (hsel.1.2.2.2.1 (D.diag n)).2.2.2.2.1)
    (fun n ↦ (S (D.diag n)).proper) D.atlas.contMDiff_immersion H hseam
  refine ⟨j, cap, R, r, P, hj, hseq, fun n ↦ ?_⟩
  obtain ⟨Z, a, b, δ, u, c, s, Hbuf, hR, hr, ⟨hsmall, I, hlift⟩, hs, _, ho, hi⟩ := hdata n
  obtain ⟨V, U, hV, hU, e, _⟩ := hcomp Hbuf hR hr
  exact ⟨Z, a, b, δ, u, c, s, I, Hbuf, hR, hr, hs, hsmall, hlift, ho, hi, V, U, hV, hU, ⟨e⟩⟩

end UnconditionalShrinkerAtlasData

end LeanGeometry.Ilmanen1995
