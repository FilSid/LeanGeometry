module

public import LeanGeometry.Ilmanen1995.CompactSurfaceGenus
public import Mathlib.Analysis.Complex.Circle
import TauCeti.Topology.Constructions.SumProd
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.Additivity
import TauCeti.AlgebraicTopology.Singular.Circle
import TauCeti.AlgebraicTopology.Singular.LocalHomology.TopHomology
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Finrank
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-! # An Euler characteristic estimate from a planar complementary cover -/

namespace LeanGeometry.Ilmanen1995.Planar

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Function Set TauCeti
open scoped Topology

private abbrev k := ULift.{0} (ZMod 2)
private noncomputable abbrev R := ModuleCat.of k k
private noncomputable abbrev H (n : ℕ) (Y : Type) [TopologicalSpace Y] :
    ModuleCat.{0} k :=
  ((singularHomologyFunctor (ModuleCat.{0} k) n).obj R).obj (TopCat.of Y)

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private theorem homology_retract (i : C(X, Y)) (r : C(Y, X))
    (h : (r.comp i).Homotopic (ContinuousMap.id X)) (n : ℕ) :
    ∃ f : H n Y →ₗ[k] H n X, Surjective f := by
  let F := (singularHomologyFunctor (ModuleCat.{0} k) n).obj R
  have hh : TopCat.Homotopy (TopCat.ofHom i ≫ TopCat.ofHom r) (𝟙 (TopCat.of X)) := h.some
  have hid : F.map (TopCat.ofHom i) ≫ F.map (TopCat.ofHom r) = 𝟙 (F.obj (TopCat.of X)) := by
    rw [← F.map_comp]
    exact (hh.congr_homologyMap_singularChainComplexFunctor _ n).trans (F.map_id _)
  refine ⟨(F.map (TopCat.ofHom r)).hom, fun z ↦ ⟨F.map (TopCat.ofHom i) z, ?_⟩⟩
  exact congrArg (fun f : H n X ⟶ H n X ↦ f z) hid

private theorem cover_surjective {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ)
    [Subsingleton (H n X)] :
    ∃ f : H n ↥(U ∩ V) →ₗ[k] H n U × H n V, Surjective f := by
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (TopCat.mayerVietoris_exact₂ R (X := TopCat.of X) hU hV hUV n)
  let f : H n ↥(U ∩ V) ⟶ H n U ⊞ H n V :=
    SSet.mayerVietorisToBiprod R
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (inter_subset_left (t := V)
        (s := U)))))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (inter_subset_right (s := U)
        (t := V))))) n
  have hf : Surjective f.hom := fun y ↦ (hex y).mp (Subsingleton.elim (α := H n X) _ _)
  let e := (ModuleCat.biprodIsoProd (H n U) (H n V)).toLinearEquiv
  exact ⟨e.toLinearMap.comp f.hom, e.surjective.comp hf⟩

private theorem first_bound (M E : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [Finite (ConnectedComponents M)] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] (hd : Module.finrank ℝ E = 1) :
    Module.Finite k (H 1 M) ∧ Module.finrank k (H 1 M) ≤ Nat.card (ConnectedComponents M) := by
  classical
  let _ := ChartedSpace.locallyPathConnectedSpace E M
  let _ := Fintype.ofFinite (ConnectedComponents M)
  choose p hp using (ConnectedComponents.surjective_coe (α := M))
  let e (c : ConnectedComponents M) := singularHomologyComplSingletonIsoOfFinrankEq R
    (chartAt E (p c)) (mem_chart_source E (p c)) (n := 0) hd
  let a (c : ConnectedComponents M) : H 1 M ⟶ localHomology R {p c} 1 :=
    (TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ R 1 ≫
      (localHomologySystemCone R M E 1).π.app (.mk (p c))
  let f : H 1 M →ₗ[k] (ConnectedComponents M → k) :=
    LinearMap.pi fun c ↦ (a c ≫ (e c).hom).hom
  have hf : Injective f := by
    intro γ δ h
    apply (singularHomologyπ_compl_univ_bijective M R 1).1
    refine Concrete.isLimit_ext _ (isLimitLocalHomologySystemCone R M E hd) _ _ fun y ↦ ?_
    let c : ConnectedComponents M := ConnectedComponents.mk y.as
    have hγδ : a c γ = a c δ :=
      (e c).toLinearEquiv.injective (congrFun h c)
    have hpath : y.as ∈ pathComponent (p c) := by
      rw [pathComponent_eq_connectedComponent, ← connectedComponents_preimage_singleton, hp]
      exact rfl
    let g : FundamentalGroupoid.mk (p c) ⟶ y :=
      Path.Homotopic.Quotient.mk (Joined.somePath hpath)
    rw [← Cone.w _ g]
    exact congrArg ((localHomologySystem R M E 1).map g) hγδ
  refine ⟨Module.Finite.of_injective f hf, ?_⟩
  simpa [Nat.card_eq_fintype_card] using LinearMap.finrank_le_finrank_of_injective hf

private theorem card_disjoint_circles (ι : Type) [TopologicalSpace ι] [DiscreteTopology ι]
    [Finite ι] : Module.finrank k (H 1 (ι × Circle)) = Nat.card ι := by
  classical
  let _ := Fintype.ofFinite ι
  let e₀ : H 1 (Σ _ : ι, Circle) ≅ ∐ fun _ : ι ↦ H 1 Circle :=
    (isColimitCofanSingularHomology (fun _ : ι ↦ TopCat.of Circle) (ModuleCat.{0} k) R 1
      ).coconePointUniqueUpToIso (colimit.isColimit _)
  let e := (Homeomorph.sigmaEquivProd ι Circle).symm.toHomotopyEquiv.singularHomologyIso R 1 ≪≫
    e₀ ≪≫ Limits.Sigma.mapIso (fun _ : ι ↦ Circle.singularHomologyOneIso R) ≪≫
    ModuleCat.coprodIsoDirectSum (fun _ : ι ↦ R)
  refine e.toLinearEquiv.finrank_eq.trans ?_
  change Module.finrank k (DirectSum ι (fun _ ↦ k)) = _
  rw [Module.finrank_directSum, Nat.card_eq_fintype_card]
  simp

private theorem card_components (Y : Type) [TopologicalSpace Y]
    [LocallyPathConnectedSpace Y] [Finite (ConnectedComponents Y)] :
    Module.finrank k (H 0 Y) = Nat.card (ConnectedComponents Y) := by
  classical
  let e := connectedComponentsEquivZerothHomotopy (X := Y)
  let _ := Fintype.ofFinite (ConnectedComponents Y)
  let _ := Fintype.ofEquiv _ e
  let f := (TopCat.of Y).singularHomology₀Iso R ≪≫
    ModuleCat.coprodIsoDirectSum (fun _ : ZerothHomotopy Y ↦ R)
  refine f.toLinearEquiv.finrank_eq.trans ?_
  change Module.finrank k (DirectSum (ZerothHomotopy Y) (fun _ ↦ k)) = _
  rw [Module.finrank_directSum, Nat.card_congr e, Nat.card_eq_fintype_card]
  simp

private theorem positive_vanish (ι : Type) [TopologicalSpace ι] [DiscreteTopology ι]
    (n : ℕ) (hn : n ≠ 0) : Subsingleton (H n (ι × ℂ)) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv ℂ (PUnit : Type)
  let he := ((ContinuousMap.HomotopyEquiv.refl ι).prodCongr e).trans
    (Homeomorph.prodPUnit ι).toHomotopyEquiv
  let _ : Subsingleton (H n ι) := ModuleCat.subsingleton_of_isZero
    (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} k)
      n R (TopCat.of ι) hn)
  exact (he.singularHomologyIso R n).toLinearEquiv.injective.subsingleton

/-- The connected components of the surface lie in separate planes. The interior side
dominates the surface up to homotopy. The complementary side dominates one circle per
plane. When the overlap has the homotopy type of a compact one-manifold, Mayer–Vietoris
bounds the first Betti number by its number of components less the number of planes. -/
public theorem euler_bound_of_cover
    {M B : Type} [TopologicalSpace M] [LocallyPathConnectedSpace M]
    [Finite (ConnectedComponents M)] [TopologicalSpace B] [T2Space B] [CompactSpace B]
    [Finite (ConnectedComponents B)] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B]
    {U V : Set (ConnectedComponents M × ℂ)}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (i : C(M, U)) (r : C(U, M)) (hi : (r.comp i).Homotopic (ContinuousMap.id M))
    (j : C(ConnectedComponents M × Circle, V)) (s : C(V, ConnectedComponents M × Circle))
    (hj : (s.comp j).Homotopic (ContinuousMap.id _))
    (e : ContinuousMap.HomotopyEquiv ↥(U ∩ V) B) :
    2 * (Nat.card (ConnectedComponents M) : ℤ) - Nat.card (ConnectedComponents B) ≤
      materialEulerCharacteristic M := by
  let ι := ConnectedComponents M
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  have hs (n : ℕ) (hn : n ≠ 0) :
      ∃ f : H n B →ₗ[k] H n M × H n (ι × Circle), Surjective f := by
    let _ := positive_vanish ι n hn
    obtain ⟨a, ha⟩ := cover_surjective hU hV hUV n
    obtain ⟨b, hb⟩ := homology_retract i r hi n
    obtain ⟨c, hc⟩ := homology_retract j s hj n
    let l := (e.singularHomologyIso R n).symm.toLinearEquiv
    exact ⟨(b.prodMap c).comp (a.comp l.toLinearMap), (hb.prodMap hc).comp
      (ha.comp l.surjective)⟩
  change _ ≤ GradedObject.eulerChar (ComplexShape.down ℕ) (fun n ↦ H n M)
  rw [GradedObject.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ {0, 1}]
  · obtain ⟨f, hf⟩ := hs 1 one_ne_zero
    obtain ⟨hfin, hle⟩ := first_bound B _ hd
    have hfst : Surjective ((LinearMap.fst k (H 1 M) (H 1 (ι × Circle))).comp f) :=
      Prod.fst_surjective.comp hf
    have hsnd : Surjective ((LinearMap.snd k (H 1 M) (H 1 (ι × Circle))).comp f) :=
      Prod.snd_surjective.comp hf
    let _ := Module.Finite.of_surjective _ hfst
    let _ := Module.Finite.of_surjective _ hsnd
    have h := (LinearMap.finrank_le_finrank_of_surjective hf).trans hle
    rw [Module.finrank_prod, card_disjoint_circles] at h
    simp [ComplexShape.χ, card_components]
    dsimp [ι] at h
    omega
  rw [GradedObject.finrankSupport_subset_iff]
  intro n hn
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hn
  obtain ⟨f, hf⟩ := hs n (by omega)
  let _ : Subsingleton (H n B) := ModuleCat.subsingleton_of_isZero
    (isZero_singularHomology_of_compactSpace (M := B) R hd (by omega : 1 < n))
  let _ : Subsingleton (H n M) := (Prod.fst_surjective.comp hf).subsingleton
  exact Module.finrank_zero_of_subsingleton

end LeanGeometry.Ilmanen1995.Planar
