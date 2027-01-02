module

public import ComplexGeometry.Sheaf.Coherent.Basic
public import ComplexGeometry.LineBundle.Cohomology.Basic
import Oka.CartanSerre
public import Oka.CohomologyScalars
public import Oka.GlobalConstants
public import ComplexGeometry.Sheaf.Function.HolomorphicFunctions
import ComplexGeometry.Sheaf.Function.HolomorphicAtlas

/-!
# Cartan–Serre finiteness for cohomology with its complex scalar action

The scalar used by the analytic atlas is selected by existence.
Evaluation identifies it with the constant holomorphic function. Thus
the identity on the abelian group is complex linear for the two actions.

The base lies in `Type` as in `moduleCohomology`. The complex chart model may lie
in a larger universe.
-/

public section

open CategoryTheory Opposite TopologicalSpace Oka
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

theorem additiveSheafMap_scalarEnd_eq (a : Grauert.Atlas (holomorphicFunctions E M))
    (A : SheafOfModules.{0} (holomorphicStructureSheaf E M)) (z : ℂ) :
    additiveSheafMap (scalarEnd A z) = Grauert.Serre.mult A (a.scalars z) := by
  have he : (show HolomorphicFunction E (⊤ : Opens M) from a.scalars z) =
      ⟨fun _ ↦ z,contMDiff_const⟩ :=
    ContMDiffMap.ext fun x ↦ a.ev_scalars z x
  change a.scalars z = _ at he
  rw [he]
  ext U x
  rfl

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [CompactSpace M]

/-- Cartan–Serre finiteness in every degree for a coherent sheaf on a compact Hausdorff
complex manifold with finite-dimensional chart model. -/
theorem IsCoherent.finiteDimensional_cohomology (hA : IsCoherent A) (q : ℕ) :
    FiniteDimensional ℂ (moduleCohomology A q) := by
  let := ChartedSpace.secondCountable_of_sigmaCompact E M
  let a := holomorphicFunctions_atlas E M
  let : Module ℂ ((additiveSheaf A).H q) := Grauert.Serre.complexModule a.scalars A q
  have : FiniteDimensional ℂ ((additiveSheaf A).H q) := Grauert.cartan_serre a hA q
  let e : (additiveSheaf A).H q →ₗ[ℂ] moduleCohomology A q :=
    { toFun := fun x ↦ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := by
        intro c x
        change Sheaf.H.map (Grauert.Serre.mult A (a.scalars c)) q x =
          Sheaf.H.map (additiveSheafMap (scalarEnd A c)) q x
        rw [additiveSheafMap_scalarEnd_eq a] }
  exact FiniteDimensional.of_surjective e (fun x ↦ ⟨x,rfl⟩)

/-- On a compact Hausdorff complex manifold with finite-dimensional chart model, the
cohomology of the sheaf of holomorphic sections of `L` is finite-dimensional in every degree. -/
theorem LineCocycle.finiteDimensional_cohomology {ι : Type*} (L : LineCocycle E M ι) (q : ℕ) :
    FiniteDimensional ℂ (L.cohomology q) :=
  L.isCoherent.finiteDimensional_cohomology q

variable (E M) in
theorem finiteDimensional_canonicalPowerCohomology (m : ℤ) (q : ℕ) :
    FiniteDimensional ℂ (moduleCohomology (canonicalPowerModule E M m) q) :=
  (isCoherent_canonicalPower E M m).finiteDimensional_cohomology q

end ComplexGeometry
