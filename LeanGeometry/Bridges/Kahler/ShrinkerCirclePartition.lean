module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleWeightedLift
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleCutoff
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleSmoothSupport
public import LeanGeometry.Analysis.NormalizeCutoffs

/-! # Finite partitions and independence of the two normalized integrals -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter KAWA MulAction Set
open scoped Manifold ContDiff Distributions Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

local notation "F" => (E [⋀^Fin (m + m)]→L[ℝ] ℂ)
local notation "U₀" => (Set (Fin (m + 2 - 1) → ℂ))

/-- Integrate the two terms separately after multiplying a field by a
function of the orbit. The second entry omits the universal factor 2π. -/
@[expose] noncomputable def weightedPairings (φ : Q → ℝ) (T : E → F) : ℂ × ℂ :=
  (C.smoothRicciPairing (C.weightedLift φ T), C.ramificationPairing (C.weightedLift φ T))

/-- A second partition refines the contribution of a compactly supported
weight on one chart. The field itself need not have compact support. -/
theorem weightedPairings_sum {ι : Type*} [Fintype ι] {φ : Q → ℝ} {ψ : ι → Q → ℝ}
    {T : E → F} {K : Set Q} (hK : IsCompact K) (hk : K ⊆ C.V)
    (hφ : ∀ b ∉ K, φ b = 0) (hs : ∀ b, ∑ i, ψ i b = 1)
    (hf : ContDiffOn ℝ ∞ (φ ∘ C.proj) (C.U : U₀))
    (hg : ∀ i, ContDiffOn ℝ ∞ (ψ i ∘ C.proj) (C.U : U₀))
    (hT : ContDiffOn ℝ ∞ T (C.U : U₀)) :
    C.weightedPairings φ T = ∑ i, C.weightedPairings (φ * ψ i) T := by
  have hu : (C.liftedOverlap C : Set E) ⊆ (C.U : U₀) := fun _ h ↦ h.1
  have ht (i : ι) : ∃ θ : 𝓓(C.liftedOverlap C, F), ⇑θ = C.weightedLift (φ * ψ i) T := by
    refine C.exists_testFunction_weightedLift C hK (fun _ h ↦ ⟨hk h, hk h⟩) ?_ ?_ (hT.mono hu)
    · intro b hb
      rw [Pi.mul_apply, hφ b hb, zero_mul]
    · exact (hf.mul (hg i)).mono hu
  choose θ he using ht
  have heq : C.weightedLift φ T = fun z ↦ ∑ i, θ i z := by
    funext z
    simp only [he]
    by_cases hz : z ∈ C.U
    · simp only [C.weightedLift_apply _ _ hz, Pi.mul_apply]
      rw [← Finset.sum_smul, ← Finset.mul_sum, hs, mul_one]
    · simp [weightedLift, indicator_of_notMem hz]
  simp only [weightedPairings, heq]
  apply Prod.ext
  · rw [Prod.fst_sum]
    exact (C.smoothRicciPairing_sum θ).trans (Finset.sum_congr rfl fun i _ ↦
      congrArg C.smoothRicciPairing (he i))
  · rw [Prod.snd_sum]
    exact (C.ramificationPairing_sum θ).trans (Finset.sum_congr rfl fun i _ ↦
      congrArg C.ramificationPairing (he i))

/-- For two finite families of charts and two subordinate partitions of
unity, compatible smooth fields give the same pair of total integrals.
Each weight is only assumed smooth on its own lift. -/
theorem sum_weightedPairings_eq [T2Space X] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → hw.circleLevel u hgen t} {b : κ → hw.circleLevel u hgen t}
    (A : ∀ i, hw.CircleQuotientChart u hgen t (a i))
    (B : ∀ j, hw.CircleQuotientChart u hgen t (b j))
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) z, z ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q z v p = w.val q z ![v, p])
    {φ : ι → Q → ℝ} {ψ : κ → Q → ℝ} {K : ι → Set Q} {L : κ → Set Q}
    {T : ι → E → F} {S : κ → E → F}
    (hk : ∀ i, IsCompact (K i)) (hl : ∀ j, IsCompact (L j))
    (hA : ∀ i, K i ⊆ (A i).V) (hB : ∀ j, L j ⊆ (B j).V)
    (ha : ∀ i q, q ∉ K i → φ i q = 0) (hb : ∀ j q, q ∉ L j → ψ j q = 0)
    (h₁ : ∀ q, ∑ i, φ i q = 1) (h₂ : ∀ q, ∑ j, ψ j q = 1)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i ∘ (A i).proj) ((A i).U : U₀))
    (hψ : ∀ j, ContDiffOn ℝ ∞ (ψ j ∘ (B j).proj) ((B j).U : U₀))
    (hT : ∀ i, ContDiffOn ℝ ∞ (T i) ((A i).U : U₀))
    (hS : ∀ j, ContDiffOn ℝ ∞ (S j) ((B j).U : U₀))
    (ht : ∀ i (g : stabilizer Circle (a i).val) (z : E), z ∈ (A i).U →
      T i z = (T i ((A i).ρ g z)).compContinuousLinearMap (((A i).ρ g).restrictScalars ℝ))
    (hs : ∀ j (g : stabilizer Circle (b j).val) (z : E), z ∈ (B j).U →
      S j z = (S j ((B j).ρ g z)).compContinuousLinearMap (((B j).ρ g).restrictScalars ℝ))
    (he : ∀ i j (P : E → E) (z : E), z ∈ (A i).liftedOverlap (B j) →
      P z ∈ (B j).liftedOverlap (A i) → IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω P z →
      (∀ᶠ y in 𝓝 z, (A i).proj y = (B j).proj (P y)) →
      T i z = (S j (P z)).compContinuousLinearMap (fderiv ℝ P z)) :
    (∑ i, (A i).weightedPairings (φ i) (T i)) = ∑ j, (B j).weightedPairings (ψ j) (S j) := by
  let := hw.orbitQuotient_t2Space u hgen t
  have hf (i : ι) (j : κ) :=
    (A i).contDiffOn_comp_proj_of_isCompact (B j) hh (hk i) (hA i) (ha i) (hφ i)
  have hg (j : κ) (i : ι) :=
    (B j).contDiffOn_comp_proj_of_isCompact (A i) hh (hl j) (hB j) (hb j) (hψ j)
  have hleft (i : ι) := (A i).weightedPairings_sum (hk i) (hA i) (ha i) h₂ (hφ i)
    (fun j ↦ hg j i) (hT i)
  have hright (j : κ) := (B j).weightedPairings_sum (hl j) (hB j) (hb j) h₁ (hψ j)
    (fun i ↦ hf i j) (hS j)
  rw [Finset.sum_congr rfl (fun i _ ↦ hleft i), Finset.sum_congr rfl (fun j _ ↦ hright j),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm (ψ j)]
  refine (A i).weightedLift_pairings_eq (B j) hh hp (φ := φ i * ψ j) (T := T i) (S := S j)
    ((hk i).inter (hl j)) (inter_subset_inter (hA i) (hB j)) ?_ ?_ ?_
    ((hT i).mono fun _ h ↦ h.1) ((hS j).mono fun _ h ↦ h.1)
    (fun g z h ↦ ht i g z h.1) (fun g z h ↦ hs j g z h.1) (he i j)
  · intro q hq
    rw [Pi.mul_apply]
    by_cases h : q ∈ K i
    · rw [hb j q (fun hy ↦ hq ⟨h, hy⟩), mul_zero]
    · rw [ha i q h, zero_mul]
  · exact ((hφ i).mul (hg j i)).mono fun _ h ↦ h.1
  · exact ((hf i j).mul (hψ j)).mono fun _ h ↦ h.1

/-- On a compact level, any cover by uniformizing charts admits a finite
smooth partition of unity. Each weight is supported in a compact subset
of its assigned image and is smooth on every chart. -/
theorem exists_finite_partition_proj [T2Space X] {ι : Type*}
    {a : ι → hw.circleLevel u hgen t} (A : ∀ i, hw.CircleQuotientChart u hgen t (a i))
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hc : IsCompact {b | u b = t}) (hv : ∀ q : Q, ∃ i, q ∈ (A i).V) :
    ∃ (s : Finset Q) (l : ↥s → ι) (φ : ↥s → Q → ℝ) (K : ↥s → Set Q),
      (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ (A (l i)).V) ∧
      (∀ i q, q ∉ K i → φ i q = 0) ∧ (∀ i q, 0 ≤ φ i q) ∧
      (∀ q, ∑ i, φ i q = 1) ∧
      ∀ (y : hw.circleLevel u hgen t) (B : hw.CircleQuotientChart u hgen t y) i,
        ContDiffOn ℝ ∞ (φ i ∘ B.proj) (B.U : U₀) := by
  let : CompactSpace (hw.circleLevel u hgen t) := isCompact_iff_compactSpace.mp hc
  have hq : IsCompact (univ : Set Q) := isCompact_univ
  obtain ⟨s, l, φ, K, hk, hsub, hz, hn, hone, hs⟩ := exists_finite_contDiff_cutoff_proj A hq hv
  obtain ⟨ψ, hn', hz', hsum, hd⟩ :=
    exists_sum_eq_one_of_nonneg_cover («E» := Fin (m + 2 - 1) → ℂ) φ K hn hone hz
  refine ⟨s, l, ψ, K, hk, hsub, hz', hn', hsum, ?_⟩
  intro y B
  exact hd B.proj (B.U : U₀) fun i ↦
    (A (l i)).contDiffOn_comp_proj_of_isCompact B hh (hk i) (hsub i) (hz i) (hs i)

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
