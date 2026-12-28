module

public import LeanGeometry.Geometry.Complex.HolomorphicSubmersion
import Mathlib.Geometry.Manifold.Complex

/-!
# Compactness of a product factor from a compact regular fiber

The Euclidean coordinates are constant by the maximum principle. The
remaining differential is still injective, hence surjective in equal
dimension. In particular there is no assumption that the second projection
has open image or that the fiber fills an entire slice.
-/

public section
namespace LeanGeometry.Kahler

open Function Set KAWA
open scoped Manifold ContDiff

local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))

variable {k m : ℕ} {F N : Type*} [TopologicalSpace F] [TopologicalSpace N]
  [ChartedSpace V(m) F] [ChartedSpace V(m) N]
  [IsManifold I(m) ω F] [IsManifold I(m) ω N]
  [CompactSpace F] [ConnectedSpace F] [PreconnectedSpace N] [T2Space N]

/-- A nonempty compact connected holomorphically immersed fiber in
ℂᵏ × N with the same dimension as N fills a slice, and N is compact. -/
theorem compact_factor_of_immersion {p : F → V(k)} {q : F → N}
    (hp : MDifferentiable I(m) I(k) p) (hq : ContMDiff I(m) I(m) ω q)
    (hi : ∀ x, Injective (mfderiv I(m) (I(k).prod I(m)) (fun y ↦ (p y,q y)) x)) :
    (∃ a : V(k), range (fun y ↦ (p y,q y)) = {a} ×ˢ (univ : Set N)) ∧ CompactSpace N := by
  obtain ⟨a, rfl⟩ := hp.exists_eq_const_of_compactSpace
  have hq' (x : F) : Surjective (mfderiv I(m) I(m) q x) := by
    have hx := hi x
    change Injective (mfderiv I(m) (I(k).prod I(m)) (fun y ↦ (a,q y)) x) at hx
    rw [mfderiv_prodMk (mdifferentiableAt_const (c := a))
      (hq x |>.mdifferentiableAt (by simp)), mfderiv_const] at hx
    have hj : Injective (mfderiv I(m) I(m) q x).toLinearMap := by
      intro u v huv
      exact hx (Prod.ext rfl huv)
    exact LinearMap.injective_iff_surjective.mp hj
  have ho := holomorphic_submersion_isOpenMap hq hq'
  have hc : IsCompact (range q) := isCompact_range hq.continuous
  have hu := IsClopen.eq_univ ⟨hc.isClosed,ho.isOpen_range⟩ (range_nonempty q)
  refine ⟨⟨a, ?_⟩, ⟨hu ▸ hc⟩⟩
  ext ⟨z,y⟩
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨(congrArg Prod.fst hx).symm,mem_univ _⟩
  · rintro ⟨hz,_⟩
    obtain ⟨x,rfl⟩ := show y ∈ range q by rw [hu]; exact mem_univ _
    exact ⟨x, Prod.ext (Eq.symm hz) rfl⟩

end LeanGeometry.Kahler
