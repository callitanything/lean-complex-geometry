module

public import ComplexGeometry.Manifold.Germ.GermPersistence
public import Mathlib.RingTheory.Localization.FractionRing
public import ComplexGeometry.Manifold.Germ.HolomorphicGerms
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Fractions of holomorphic germs and their local representatives
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] {x a : M} {f g : M → ℂ}

variable (E x) in
/-- The fraction field of the holomorphic local ring. -/
abbrev meromorphicGerms := FractionRing (holomorphicGerms E x)

namespace holomorphicGerms

variable (E x) in
/-- Holomorphic germs embed as fractions with denominator one. -/
def toFraction : holomorphicGerms E x →ₐ[ℂ] meromorphicGerms E x :=
  IsScalarTower.toAlgHom ℂ _ _

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem injective_toFraction : Injective (toFraction E x) :=
  IsFractionRing.injective _ _

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
@[simp] theorem toFraction_eq_zero_iff {r : holomorphicGerms E x} :
    toFraction E x r = 0 ↔ r = 0 :=
  map_eq_zero_iff _ injective_toFraction

end holomorphicGerms

namespace MeromorphicFunction

open holomorphicGerms

variable {u v : ∀ y : M, meromorphicGerms E y}

variable (E) in
/-- A denominator must be a nonzero germ. Its value at the center may be zero. -/
def RepresentsAt (u : ∀ y : M, meromorphicGerms E y) (f g : M → ℂ) (x : M) : Prop :=
  ∃ (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x) (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x),
    ofFun hg ≠ 0 ∧ u x = toFraction E x (ofFun hf) / toFraction E x (ofFun hg)

theorem RepresentsAt.zero_iff (h : RepresentsAt E u f g x) :
    u x = 0 ↔ f =ᶠ[𝓝 x] 0 := by
  obtain ⟨hf, hg, hn, he⟩ := h
  rw [he, div_eq_zero_iff, toFraction_eq_zero_iff, toFraction_eq_zero_iff,
    or_iff_left hn, ofFun_eq_zero_iff]

theorem representsAt_const (c : ℂ) (x : M) :
    RepresentsAt E (algebraMap ℂ (∀ y : M, meromorphicGerms E y) c) (fun _ ↦ c) 1 x := by
  refine ⟨contMDiffAt_const, contMDiffAt_const, one_ne_zero, ?_⟩
  change algebraMap ℂ (meromorphicGerms E x) c =
    toFraction E x (algebraMap ℂ (holomorphicGerms E x) c) / toFraction E x 1
  rw [map_one, div_one, AlgHom.commutes]

end MeromorphicFunction

end ComplexGeometry
