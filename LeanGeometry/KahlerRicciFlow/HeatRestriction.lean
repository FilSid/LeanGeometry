module

public import LeanGeometry.KahlerRicciFlow.PotentialExponent
public import LeanGeometry.Analysis.PDE.MovingRestriction
import all LeanGeometry.KahlerRicciFlow.PotentialExponent

/-!
# Translation of the top fields on smaller coordinate cylinders

Restriction to a smaller patch permits spatial translations. The map
on the real components of all Levi entries is continuous in operator
norm when the output exponent is halved.
-/

public section
namespace KAWA
open Set Filter LeanGeometry
open scoped Topology

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
variable {n : ℕ} {X : Type*} {s : Finset X} {K L : X → Set (Fin n → ℂ)}
  {A : Set (Fin n → ℂ)} {α : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
local notation "P" => ChartPoints s L

/-- Use an arbitrary set of admissible translations and arbitrary
smaller patches. No modulus of continuity for the Hölder quotients
themselves is assumed. -/
theorem exists_translated_pieces (hα : 0 < α)
    (hs : ∀ i : ↥s, ∀ z ∈ L i, ∀ h ∈ A, z + h ∈ K i) :
    ∃ T : ↥A → ↥(chartPieces s K α) →L[ℝ] ↥(chartPieces s L (α/2)),
      Continuous T ∧ ∀ h u (p : P), (T h u).val.1 p =
        u.val.1 ⟨p.1,⟨(p.2.val.1,p.2.val.2+h.val),p.2.property.1,
          hs _ _ p.2.property.2 h.val h.property⟩⟩ := by
  let shift (h : ↥A) (i : ↥s) (p : ↥(J ×ˢ L i)) : ↥(J ×ˢ K i) :=
    ⟨(p.val.1,p.val.2+h.val),p.property.1,hs _ _ p.property.2 _ h.property⟩
  let φ (h : ↥A) (p : P) : ChartPoints s K := ⟨p.1,shift h p.1 p.2⟩
  let ψ (h : ↥A) (q : (Σ i : ↥s, ↥(J ×ˢ L i) × ↥(J ×ˢ L i))) :
      (Σ i : ↥s, ↥(J ×ˢ K i) × ↥(J ×ˢ K i)) := ⟨q.1,shift h _ q.2.1,shift h _ q.2.2⟩
  let d (q : (Σ i : ↥s, ↥(J ×ˢ L i) × ↥(J ×ˢ L i))) := (dist q.2.1.val.2 q.2.2.val.2 ^ 2 +
      |q.2.1.val.1 - q.2.2.val.1|) ^ (α/2)
  let δ (h k : ↥A) := (dist k.val h.val ^ 2) ^ (α / 2)
  unfold chartPieces
  refine holderGraph.exists_continuous_restriction (d := d) (fun _ ↦ half_power _ _ _)
    φ ψ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_ δ (fun _ _ ↦ by unfold δ; positivity) ?_ ?_
  · intro h q
    dsimp only [d,ψ,shift]
    rw [dist_add_right]
  · intro h
    have hc : Continuous (δ h) := by
      unfold δ
      exact ((continuous_subtype_val.dist continuous_const).pow 2).rpow_const
        (fun _ ↦ Or.inr (half_pos hα).le)
    simpa [δ,Real.zero_rpow (half_pos hα).ne'] using hc.tendsto h
  intro h k u p
  by_cases he : k = h
  · subst k
    rw [sub_self,norm_zero]
    unfold δ
    positivity
  have hδ : 0 < δ h k := Real.rpow_pos_of_pos
    (pow_pos (dist_pos.mpr (fun e ↦ he (Subtype.ext e))) _) _
  have hz := ((holderGraph.norm_le_iff u (norm_nonneg _)).mp le_rfl).2
    (⟨p.1,shift k _ p.2,shift h _ p.2⟩ : (Σ i : ↥s, ↥(J ×ˢ K i) × ↥(J ×ˢ K i)))
  dsimp only [shift] at hz
  rw [dist_add_left,sub_self,abs_zero,add_zero,norm_div,Real.norm_of_nonneg hδ.le] at hz
  rw [mul_comm]
  exact (div_le_iff₀ hδ).mp hz

end KAWA
