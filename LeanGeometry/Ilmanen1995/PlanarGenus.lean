module

public import LeanGeometry.Ilmanen1995.CompactSurfaceGenus
import LeanGeometry.Ilmanen1995.PlanarCover
import LeanGeometry.Ilmanen1995.PlanarHomology
import LeanGeometry.Ilmanen1995.SubsurfaceInteriorRetraction
import TauCeti.Geometry.Manifold.Boundary.Charts

/-! # The material genus of a planar region -/

namespace LeanGeometry.Ilmanen1995

open Function Set
open scoped ContDiff Manifold Topology

local notation "Plane" => ℝ × ℝ

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] {n : ℕ∞ω}

/-- A compact subsurface admitting a continuous injection into the plane
has nonpositive signed capped Euler defect, including when disconnected. -/
public theorem CompactSmoothSubsurface.twiceEulerDefect_nonpos_of_injective
    (S : CompactSmoothSubsurface M n) (hn : n ≠ 0)
    {f : S.carrier → Plane} (hf : Continuous f) (hi : Injective f) :
    S.twiceEulerDefect ≤ 0 := by
  let _ := S.atlas
  let _ : CompactSpace S.carrier := isCompact_iff_compactSpace.mp S.isCompact_carrier
  let _ := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S.carrier
  let _ := S.finite_components
  let _ : CompactSpace S.boundary := isCompact_iff_compactSpace.mp (S.isCompact_boundary hn)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) S.boundary :=
    TauCeti.boundaryChartedSpace (n := 1) (M := S.carrier)
  let _ := S.finite_boundaryComponents hn
  let F := Complex.equivRealProdCLM.symm
  obtain ⟨U, V, hU, hV, hUV, ⟨a⟩, ⟨e⟩, j, s, hj⟩ :=
    Planar.exists_complementary_cover (B := S.boundary) rfl
      (S.isCompact_boundary hn).isClosed.isOpen_compl
      (F.continuous.comp hf) (F.injective.comp hi)
  obtain ⟨i, r, hr⟩ := exists_homotopy_retract_boundary_compl S hn
  let i' := a.toHomotopyEquiv.toFun.comp i
  let r' := r.comp a.toHomotopyEquiv.invFun
  have he : r'.comp i' = r.comp i := ContinuousMap.ext fun x ↦
    congrArg r (a.symm_apply_apply (i x))
  have hi' : (r'.comp i').Homotopic (ContinuousMap.id _) := he.symm ▸ hr
  have hj' : (s.comp j).Homotopic (ContinuousMap.id _) := by rw [hj]
  exact sub_nonpos.mpr (Planar.euler_bound_of_cover hU hV hUV i' r' hi' j s hj' e)

/-- Every material region in a space admitting a continuous injection into
the plane has zero genus, computed over all compact smooth subsurfaces. -/
public theorem materialTwiceCappedGenus_eq_zero_of_injective
    (hn : n ≠ 0) (U : Set M) {f : M → Plane} (hf : Continuous f) (hi : Injective f) :
    materialTwiceCappedGenus n U = 0 := by
  refine le_antisymm ?_ zero_le
  rw [← Nat.cast_zero (R := ℕ∞), materialTwiceCappedGenus_le_nat_iff]
  intro S _
  rw [Nat.cast_zero]
  exact S.twiceEulerDefect_nonpos_of_injective hn (hf.comp continuous_subtype_val)
    (hi.comp Subtype.val_injective)

/-- Every subset of the material plane has zero extended capped genus. -/
public theorem materialTwiceCappedGenus_plane (hn : n ≠ 0) (U : Set Plane) :
    materialTwiceCappedGenus n U = 0 :=
  materialTwiceCappedGenus_eq_zero_of_injective hn U continuous_id injective_id

end LeanGeometry.Ilmanen1995
