module

public import LeanGeometry.Ilmanen1995.PiecewiseInnerPolygonAnnulus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Literal agreement of the local chord and the signed material collar -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set Schoenflies
open scoped unitInterval

local notation "S¹" => AddCircle (1 : ℝ)
local notation "Q" => Schoenflies.Plane

/-- Test a point on the actual polygon wall in an independent local
inverse of the forward material track. The global signed coordinates
identify the phase and determine the actual material depth. -/
public theorem PiecewiseCollarPolygon.chord_track_agreement
    {e : OpenPartialHomeomorph Q (S¹ × ℝ)} {R h : ℝ} {m : ℕ}
    (mesh : PiecewiseCollarPolygon e R h m)
    (hBand : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ e.target) {a η : ℝ} (hη : η ≠ 0)
    (hR : 0 < R) {ν : ℝ → S¹} (P : ℝ × ℝ → Q)
    (i : Fin (m+3)) :
    let l : ℝ → Q := lineMap
      (e.symm ((((i.val : ℝ) / ((m+3 : ℕ) : ℝ) : ℝ) : S¹),h))
      (e.symm (((((i.val+1 : ℕ) : ℝ) / ((m+3 : ℕ) : ℝ) : ℝ) : S¹),h))
    ∀ (t : ℝ), t ∈ Icc 0 1 → ∀ (x s : ℝ),
      (ν x,a-s/η) ∈ e.target → P (x,s) = e.symm (ν x,a-s/η) → l t = P (x,s) →
      ∃ q ∈ Icc ((i.val : ℝ) / ((m+3 : ℕ) : ℝ))
          (((i.val+1 : ℕ) : ℝ) / ((m+3 : ℕ) : ℝ)),
        ν x = (q : S¹) ∧ s = η*(a-mesh.height (ν x)) := by
  intro l t ht x s hs hTrack heq
  obtain ⟨q,hMono,h0,h1,hImage,hRead⟩ := mesh.wall_phase i
  have hWall : ((q t : S¹),mesh.height (q t : S¹)) ∈ e.target :=
    hBand ⟨mem_univ _,(mesh.height_mem _).1,(mesh.height_mem _).2.trans hR⟩
  have hPair : (ν x,a-s/η) = ((q t : S¹),mesh.height (q t : S¹)) :=
    e.symm.injOn hs hWall (hTrack.symm.trans (heq.symm.trans (hRead t ht)))
  refine ⟨q t,hImage ▸ mem_image_of_mem q ht,congrArg Prod.fst hPair,?_⟩
  have hDepth := congrArg Prod.snd hPair
  have hPhase := congrArg Prod.fst hPair
  change a-s/η = mesh.height (q t : S¹) at hDepth
  change ν x = (q t : S¹) at hPhase
  rw [hPhase]
  field_simp at hDepth
  linarith

end LeanGeometry.Ilmanen1995
