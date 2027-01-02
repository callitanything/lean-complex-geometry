module

import ComplexGeometry.Sheaf.Function.HolomorphicAtlas
import ComplexGeometry.LineBundle.Sheaf.LocallyFree
public import Oka.Coherent
import ComplexGeometry.Sheaf.Module.Gluing.OpenTrivialization
import ComplexGeometry.Manifold.Chart.ChartCovers
import Oka.OpenAtlas
import Oka.AtlasCoherence
import Oka.LocalGrauert
import Oka.FiniteGrauert
public import ComplexGeometry.LineBundle.Sheaf.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Countable

/-!
# Coherence of the structure sheaf and of line bundles

A module is coherent if it is of finite type and the relations of any
finite family of sections over an open set are of finite type there.

The base and rings lie in `Type` as in the definition of coherence for module sheaves
over the structure sheaf.
-/

public noncomputable section

open CategoryTheory TopologicalSpace Oka
open scoped Manifold ContDiff

namespace ComplexGeometry

section Modules

variable {M : Type} [TopologicalSpace M] {R : TopCat.Sheaf RingCat.{0} (TopCat.of M)}
  {A B : SheafOfModules.{0} R}

/-- A sheaf of modules of finite type for which the relations among every finite tuple
of sections over any open set form a sheaf of finite type. -/
abbrev IsCoherent (A : SheafOfModules.{0} R) : Prop := AnalyticSheaf.Coherent R A

theorem IsCoherent.of_iso (h : IsCoherent A) (e : A ≅ B) : IsCoherent B :=
  Transfer.coherent_via_iso e.symm h

theorem IsCoherent.isFiniteType (h : IsCoherent A) : A.IsFiniteType := h.1

theorem isCoherent_of_localUnitIso (hr : IsCoherent (SheafOfModules.unit R))
    (h : ∀ x : M, ∃ U : Opens M, x ∈ U ∧ Nonempty (SheafOfModules.unit (R.over U) ≅
      A.over U)) : IsCoherent A := by
  apply Grauert.coherent_of_basis
  intro x U hx
  obtain ⟨V,hy,⟨e⟩⟩ := h x
  refine ⟨U ⊓ V,inf_le_left,⟨hx,hy⟩,?_⟩
  apply Transfer.coherent_via_iso (restrictUnitIso inf_le_right e).symm
  exact Stein.Open.coherent _ hr

end Modules

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M]

/-- Oka's coherence theorem on the manifold. -/
theorem isCoherent_structureSheaf :
    IsCoherent (SheafOfModules.unit (holomorphicStructureSheaf E M)) := by
  let := ChartedSpace.locallyCompactSpace E M
  apply Grauert.coherent_of_basis
  intro p U hp
  obtain ⟨V,hV,hpV,hs⟩ := exists_secondCountable_open E hp
  let := V.isOpen.locallyCompactSpace
  exact ⟨V,hV,hpV,(Grauert.Locality.sub_atlas (holomorphicFunctions_atlas E M) V).coherent⟩

variable {E M} in
theorem LineCocycle.isCoherent {ι : Type*} (L : LineCocycle E M ι) :
    IsCoherent L.moduleSheaf :=
  isCoherent_of_localUnitIso (isCoherent_structureSheaf (E := E) (M := M))
    (fun x ↦ ⟨_, L.mem_domain x, ⟨L.moduleOverIso (L.indexAt x)⟩⟩)

theorem isCoherent_canonicalPower (m : ℤ) : IsCoherent (canonicalPowerModule E M m) :=
  ((canonicalLine E M).power m).isCoherent.of_iso (canonicalLineModuleIso E M m)

end ComplexGeometry
