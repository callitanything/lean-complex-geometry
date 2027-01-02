module

import Oka.CartanSerre
import Oka.GrauertVanishing
public import ComplexGeometry.Sheaf.Coherent.Basic
public import ComplexGeometry.Sheaf.Cohomology.Basic
import ComplexGeometry.Sheaf.Function.HolomorphicAtlas

/-!
# A uniform bound for cohomology of coherent modules on a compact complex manifold
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

open Oka Oka.AnalyticSheaf Oka.Grauert Oka.Grauert.Serre

/-- A bound for all coherent modules on the manifold. This argument
does not prescribe the bound in terms of the complex dimension. -/
theorem exists_cohomology_bound (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (M : Type) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [CompactSpace M] :
    ∃ n, ∀ A : SheafOfModules.{0} (holomorphicStructureSheaf E M), IsCoherent A →
      ∀ q : ℕ, n ≤ q → Subsingleton (moduleCohomology A q) := by
  let := ChartedSpace.secondCountable_of_sigmaCompact E M
  let a := holomorphicFunctions_atlas E M
  let : Nonempty Pt := ⟨⟨0,trivial⟩⟩
  let g := toPoint (terminal M) a point
  obtain ⟨C⟩ := pairCover a (proper_terminal (X := M)) (⟨0,trivial⟩ : Pt)
  refine ⟨max 1 C.s.card,fun A hA q hq ↦ ?_⟩
  have htop : ⊤ ≤ C.base := fun p _ ↦ (Subsingleton.elim (⟨0,trivial⟩ : Pt) p) ▸ C.mem
  have hz := C.zeroOn g point_atlas hA (q := q) (by omega) (by omega) htop
  let e := pointEquiv g.ringMap point_atlas.scalars A q
  change Subsingleton ((Oka.Grauert.under A).H q)
  constructor
  intro x y
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective y
  exact congrArg e ((hz u).trans (hz v).symm)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [CompactSpace M]

theorem IsCoherent.eventually_subsingleton_cohomology (hA : IsCoherent A) :
    ∀ᶠ q in atTop, Subsingleton (moduleCohomology A q) := by
  obtain ⟨n,h⟩ := exists_cohomology_bound E M
  exact (eventually_ge_atTop n).mono fun q hq ↦ h A hA q hq

end ComplexGeometry
