module

import ComplexGeometry.Sheaf.Support.FiniteSupport
public import Oka.GrauertSupport
import Oka.CartanSerre
public import ComplexGeometry.Sheaf.Coherent.Basic
public import ComplexGeometry.Sheaf.Cohomology.Basic
public import ComplexGeometry.Sheaf.Module.Local.ModuleStalk
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Sheaf.Function.HolomorphicAtlas
import ComplexGeometry.Sheaf.Stalk.StalkExact

/-!
# Finiteness of cohomology for coherent modules with compact support
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

open Oka Grauert Grauert.Serre

theorem moduleSupport_subset_of_stalk {S : Set M} (hc : IsClosed S)
    (hs : ∀ x ∉ S, Subsingleton (moduleStalk A x)) : moduleSupport A ⊆ S := by
  intro x hx
  by_contra hn
  apply hx
  refine ⟨⟨Sᶜ,hc.isOpen_compl⟩,hn,?_⟩
  intro U i t
  apply eq_of_moduleGerm_eq
  intro y hy
  exact (hs y (i hy)).elim _ _

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M]
  [SecondCountableTopology M]

/-- Apply Grauert on the closed support to the map to a point. -/
theorem IsCoherent.finiteDimensional_cohomology_of_compactSupport
    (hA : IsCoherent A) (hc : IsCompact (moduleSupport A)) (q : ℕ) :
    FiniteDimensional ℂ (moduleCohomology A q) := by
  let := ChartedSpace.locallyCompactSpace E M
  let a := holomorphicFunctions_atlas E M
  let : Nonempty Pt := ⟨⟨0,trivial⟩⟩
  let g := toPoint (Serre.terminal M) a point
  have h := proper_on_support g a point_atlas (properSupport_of_compact _ hc) hA q
  have hr := finite_of_direct g.ringMap point_atlas.scalars point_atlas.scalars_onto q h.1
  rw [g.scalars a point_atlas] at hr
  let : Module ℂ ((additiveSheaf A).H q) := complexModule a.scalars A q
  have : FiniteDimensional ℂ ((additiveSheaf A).H q) := hr
  let e : (additiveSheaf A).H q →ₗ[ℂ] moduleCohomology A q :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := by
        intro c v
        change Sheaf.H.map (mult A (a.scalars c)) q v =
          Sheaf.H.map (additiveSheafMap (scalarEnd A c)) q v
        rw [additiveSheafMap_scalarEnd_eq a] }
  exact Module.Finite.of_surjective e (fun v ↦ ⟨v,rfl⟩)

theorem IsCoherent.finiteDimensional_moduleStalk_of_finite {S : Set M} (hA : IsCoherent A)
    (hf : S.Finite) (hs : ∀ x ∉ S, Subsingleton (moduleStalk A x)) (x : M) :
    FiniteDimensional ℂ (moduleStalk A x) := by
  have hc := hf.isCompact.of_isClosed_subset (support_closed A)
    (moduleSupport_subset_of_stalk hf.isClosed hs)
  have := hA.finiteDimensional_cohomology_of_compactSupport hc 0
  exact (hasDiscreteStalkSupport_of_finite hf hs).finiteDimensional_moduleStalk x

end ComplexGeometry
