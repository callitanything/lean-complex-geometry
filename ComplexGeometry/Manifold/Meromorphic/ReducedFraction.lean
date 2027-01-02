module

import ComplexGeometry.Manifold.Meromorphic.FractionIdentity
public import Mathlib.RingTheory.Localization.NumDen
public import ComplexGeometry.Manifold.Meromorphic.Basic
import ComplexGeometry.Manifold.Germ.GermPersistence

/-!
# Reduced representatives of a meromorphic function on a neighborhood
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] {x a : M} {f g : M → ℂ}

namespace MeromorphicFunction

open holomorphicGerms

variable {u v : ∀ y : M, meromorphicGerms E y}

variable (E) in
/-- The numerator and denominator have no common nonunit factor at the
center. Both values may vanish there. -/
structure ReducedAt (u : ∀ y : M, meromorphicGerms E y) (f g : M → ℂ) (x : M) : Prop where
  first : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x
  second : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x
  nonzero : ofFun second ≠ 0
  quotient : u x = toFraction E x (ofFun first) / toFraction E x (ofFun second)
  relativelyPrime : IsRelPrime (ofFun first) (ofFun second)

theorem ReducedAt.represents (h : ReducedAt E u f g x) : RepresentsAt E u f g x :=
  ⟨h.first, h.second, h.nonzero, h.quotient⟩

theorem ReducedAt.eventually {F : meromorphicFunctions E M} (h : ReducedAt E F.val f g x) :
    ∀ᶠ y in 𝓝 x, ReducedAt E F.val f g y := by
  filter_upwards [h.represents.eventually,
    eventually_isRelPrime_ofFun h.first h.second h.relativelyPrime] with y hy hp
  obtain ⟨hf, hg, hn, he⟩ := hy
  obtain ⟨_, _, hp⟩ := hp
  exact ⟨hf, hg, hn, he, hp⟩

open IsFractionRing in
theorem exists_reducedAt (u : ∀ y : M, meromorphicGerms E y) (x : M) :
    ∃ f g : M → ℂ, ReducedAt E u f g x := by
  let R := holomorphicGerms E x
  obtain ⟨f, hf, hnum⟩ := exists_rep (num R (u x))
  obtain ⟨g, hg, hden⟩ := exists_rep (den R (u x)).val
  refine ⟨f, g, hf, hg, ?_, ?_, ?_⟩
  · rw [hden]
    exact mem_nonZeroDivisors_iff_ne_zero.mp (den R (u x)).property
  · rw [hnum, hden]
    exact (mk'_num_den' R (u x)).symm
  · rw [hnum, hden]
    exact num_den_reduced R (u x)

/-- A single reduced pair works throughout a neighborhood. -/
theorem exists_reduced_representatives (F : meromorphicFunctions E M) (x : M) :
    ∃ f g : M → ℂ, ∀ᶠ y in 𝓝 x, ReducedAt E F.val f g y := by
  obtain ⟨f, g, h⟩ := exists_reducedAt F.val x
  exact ⟨f, g, h.eventually⟩

end MeromorphicFunction

end ComplexGeometry
