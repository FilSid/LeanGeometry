module

public import LeanGeometry.Geometry.Kahler.FiberProjection
public import LeanGeometry.Geometry.Complex.RealModel
public import Mathlib.Topology.Sets.Opens

/-! # Compatible domains in the two Euclidean models

The local product parametrization and its section can be restricted to
any prescribed neighborhoods of the point and of its projection. The
resulting open sets are expressed in the models used by the weak tests.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Function Filter Set Topology TopologicalSpace
open scoped ContDiff

variable {n k r : ℕ}
local notation "V(" j ")" => (Fin j → ℂ)
local notation "E(" j ")" => EuclideanSpace ℂ (Fin j)

/-- A neighborhood on which the submersion is a projection and a
holomorphic section through the given point, with mutually compatible
domains and a holomorphic inverse to the total-space parametrization. -/
theorem exists_projection_domains (σ : Fin n ≃ Fin k ⊕ Fin r) {F : V(n) → V(k)}
    {z : V(n)} (ha : ContDiffAt ℂ ω F z) (hs : Surjective (fderiv ℂ F z))
    {A : Set V(n)} {C : Set V(k)} (hA : A ∈ 𝓝 z) (hC : C ∈ 𝓝 (F z)) :
    ∃ (P : OpenPartialHomeomorph V(n) V(n)) (S : V(k) → V(n))
      (D : Opens E(n)) (B : Opens E(k)),
      z ∈ P.target ∧ S (F z) = z ∧ euclideanModelEquiv n (P.symm z) ∈ D ∧
      euclideanModelEquiv k (F z) ∈ B ∧
      (∀ y ∈ D, let v := (euclideanModelEquiv n).symm y
        v ∈ P.source ∧ P v ∈ A ∧ ContDiffAt ℂ ω P v ∧ ContDiffAt ℂ ω P.symm (P v) ∧
        F (P v) = horizontalProjection σ v ∧ euclideanModelEquiv k (horizontalProjection σ v) ∈ B) ∧
      ∀ x ∈ B, let u := (euclideanModelEquiv k).symm x
        u ∈ C ∧ S u ∈ A ∧ S u ∈ P.target ∧ ContDiffAt ℂ ω S u ∧ F (S u) = u ∧
        euclideanModelEquiv n (P.symm (S u)) ∈ D := by
  obtain ⟨P, S, hz, hi, hP, hproj, hSz, hS, hright⟩ := exists_projection_chart σ ha hs
  let U := {v | v ∈ P.source ∧ P v ∈ A ∧ ContDiffAt ℂ ω P v ∧ ContDiffAt ℂ ω P.symm (P v)}
  have hu : P.symm z ∈ interior U := by
    have hpz : Tendsto P (𝓝 (P.symm z)) (𝓝 z) := by
      simpa only [P.right_inv hz] using hP.continuousAt.tendsto
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [P.open_source.mem_nhds (P.map_target hz), hpz hA, hP.eventually (by simp),
      hpz.eventually (hi.eventually (by simp))] with v hv hA' hp hi'
    exact ⟨hv, hA', hp, hi'⟩
  let W := {u | u ∈ C ∧ S u ∈ A ∧ S u ∈ P.target ∧ ContDiffAt ℂ ω S u ∧ F (S u) = u ∧
    P.symm (S u) ∈ interior U}
  have hw : F z ∈ interior W := by
    have hs' : Tendsto S (𝓝 (F z)) (𝓝 z) := by
      simpa only [hSz] using hS.continuousAt.tendsto
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hC, hs' hA, hright, hS.eventually (by simp),
      hs' (hi.continuousAt (isOpen_interior.mem_nhds hu))] with v hv hAv hrv hsv hi'
    exact ⟨hv, hAv, hrv.1, hsv, hrv.2, hi'⟩
  let D : Opens E(n) :=
    ⟨(euclideanModelEquiv n).symm ⁻¹'
      (interior U ∩ horizontalProjection σ ⁻¹' interior W),
      (isOpen_interior.inter (isOpen_interior.preimage (horizontalProjection σ).continuous)).preimage
        (euclideanModelEquiv n).symm.continuous⟩
  let B : Opens E(k) := ⟨(euclideanModelEquiv k).symm ⁻¹' interior W,
    isOpen_interior.preimage (euclideanModelEquiv k).symm.continuous⟩
  have hb (u : V(k)) (hu : u ∈ interior W) : euclideanModelEquiv k u ∈ B := by
    change (euclideanModelEquiv k).symm (euclideanModelEquiv k u) ∈ interior W
    rwa [(euclideanModelEquiv k).symm_apply_apply]
  have hd (u : V(k)) (htu : S u ∈ P.target) (hfu : F (S u) = u)
      (hu : u ∈ interior W) (hv : P.symm (S u) ∈ interior U) :
      euclideanModelEquiv n (P.symm (S u)) ∈ D := by
    change (euclideanModelEquiv n).symm (euclideanModelEquiv n (P.symm (S u))) ∈
      interior U ∩ horizontalProjection σ ⁻¹' interior W
    rw [(euclideanModelEquiv n).symm_apply_apply]
    refine ⟨hv, ?_⟩
    change horizontalProjection σ (P.symm (S u)) ∈ interior W
    rwa [← hproj _ (P.map_target htu), P.right_inv htu, hfu]
  refine ⟨P, S, D, B, hz, hSz, ?_, hb _ hw, ?_, ?_⟩
  · have h := hd (F z) (by rwa [hSz]) (by rw [hSz]) hw (by rwa [hSz])
    rwa [hSz] at h
  · intro y hy
    let v := (euclideanModelEquiv n).symm y
    change v ∈ interior U ∩ horizontalProjection σ ⁻¹' interior W at hy
    obtain ⟨hv, hv', hv₁, hv₂⟩ := show v ∈ U from interior_subset hy.1
    exact ⟨hv, hv', hv₁, hv₂, hproj _ hv, hb _ hy.2⟩
  · intro x hx
    let u := (euclideanModelEquiv k).symm x
    change u ∈ interior W at hx
    obtain ⟨hu, hv, ht, hS', he, hi'⟩ := show u ∈ W from interior_subset hx
    exact ⟨hu, hv, ht, hS', he, hd _ ht he hx hi'⟩

end LeanGeometry.Kahler
