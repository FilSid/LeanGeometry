module

import LeanGeometry.Bridges.Kahler.PrimitiveDescent
import LeanGeometry.Bridges.Kahler.PrimitiveLimit
import Mathlib.Util.AssertNoSorry

/-! # Unique descent over compact connected holomorphic fibers -/

open LeanGeometry.Kahler
open Filter Set KAWA Topology
open Real (exp exp_pos tendsto_exp_neg_atTop_nhds_zero)
open scoped ContDiff Manifold

variable {m n : ℕ} {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [ChartedSpace (Fin n → ℂ) X]
local notation "W" => (Fin m → ℂ)
local notation "V" => (Fin n → ℂ)

example (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    {U : ℝ → X → ℝ} {G : X → ℝ} {a : ℝ} (ha : 0 < a)
    (hU : TendstoLocallyUniformly U (fun x ↦ G x / a) atTop) (hg : Continuous G)
    (hd : ∀ (s : ℝ) (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℝ 2 (U s ∘ e.val.symm) z ∧ ∀ u v,
        exp (-2 * a * s) * pullbackPairing w (Φ s) e z u v =
          exp (-2 * a * s) * w.val e z ![u,v] + localDDC (U s ∘ e.val.symm) z ![u,v])
    (hp : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ (v : V) (s : ℝ),
      0 ≤ exp (-2 * a * s) * pullbackPairing w (Φ s) e z v (Complex.I • v))
    {D : Set X} (π : C(D,S)) (hπ : IsQuotientMap π)
    (Y : S → Type*) [∀ s, TopologicalSpace (Y s)] [∀ s, ChartedSpace (Fin m → ℂ) (Y s)]
    [∀ s, CompactSpace (Y s)] [∀ s, PreconnectedSpace (Y s)]
    (i : ∀ s, Y s → X) (hi : ∀ s, Continuous (i s))
    (hh : ∀ s (d : Chart m (Y s)) (e : Chart n X) z, z ∈ d.val.target →
      i s (d.val.symm z) ∈ e.val.source → ContDiffAt ℂ 2 (e.val ∘ i s ∘ d.val.symm) z)
    (hcover : ∀ s (x : D), π x = s → ∃ y, i s y = x) :
    ∃! b : C(S,ℝ), ∀ x : D, G x = b (π x) :=
  existsUnique_descended_potential w Φ ha hU hg hd hp π hπ Y i hi hh hcover

assert_no_sorry LeanGeometry.Kahler.existsUnique_descended_potential

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    {D : Set X} (π : C(D,S)) (hπ : IsQuotientMap π)
    (Y : S → Type*) [∀ s, TopologicalSpace (Y s)] [∀ s, ChartedSpace (Fin m → ℂ) (Y s)]
    [∀ s, CompactSpace (Y s)] [∀ s, PreconnectedSpace (Y s)]
    (i : ∀ s, Y s → X) (hi : ∀ s, Continuous (i s))
    (hh : ∀ s (d : Chart m (Y s)) (e : Chart n X) z, z ∈ d.val.target →
      i s (d.val.symm z) ∈ e.val.source → ContDiffAt ℂ 2 (e.val ∘ i s ∘ d.val.symm) z)
    (hcover : ∀ s (x : D), π x = s → ∃ y, i s y = x) :
    ∃ (b : ℝ) (Φ : Flow ℝ X) (G : X → ℝ),
      TendstoLocallyUniformly (fun (t : ℝ) (x : X) ↦ exp (-2 * a * t) * (f (Φ t x) + b)) G atTop ∧
      (∀ t x, G (Φ t x) = exp (2 * a * t) * G x) ∧
      ∃! g : C(S,ℝ), ∀ x : D, G x = g (π x) := by
  obtain ⟨b,Φ,G,_,_,hG,hlim,hU,hd,_,_,hscale,_,hp⟩ := hs.exists_primitive_limit hR
  exact ⟨b,Φ,G,hlim,hscale,existsUnique_descended_potential w Φ hs.scale_pos hU hG hd
    (fun e z hz v t ↦ ((hp e z hz v).2 t).1) π hπ Y i hi hh hcover⟩
