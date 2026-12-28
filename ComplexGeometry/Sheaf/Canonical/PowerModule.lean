module

public import ComplexGeometry.Sheaf.Function.Structure
public import ComplexGeometry.Sheaf.Canonical.CanonicalPower
public import ComplexGeometry.Manifold.Canonical.Section.PowerModule

/-!
# Canonical powers as modules over the structure sheaf

The additive groups, restrictions and gluing come from the sheaf of
complex vector spaces. This upgrade also remembers the local action of
the ring of holomorphic functions. In degree zero it gives the unit module.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

/-- Equip a sheaf of vector spaces with compatible actions of the rings
of sections. The additive presheaf stays the same. -/
def modulesOfVectorSheaf {X : TopCat.{0}} (R : TopCat.Sheaf RingCat.{0} X)
    (F : TopCat.Sheaf (ModuleCat.{0} ℂ) X)
    [act : ∀ U, Module (R.obj.obj U) (F.obj.obj U)]
    (h : ∀ ⦃U V⦄ (i : U ⟶ V) (r : R.obj.obj U) (s : F.obj.obj U),
      F.obj.map i (r • s) = (R.obj.map i r) • F.obj.map i s) :
    SheafOfModules.{0} R where
  val :=
    letI : ∀ U, Module (R.obj.obj U) ((F.obj ⋙ forget₂ _ Ab).obj U) := act
    PresheafOfModules.ofPresheaf (R := R.obj) (F.obj ⋙ forget₂ _ Ab) h
  isSheaf := by
    change CategoryTheory.Presheaf.IsSheaf _ (F.obj ⋙ forget₂ _ Ab)
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget Ab) _).mpr
    exact (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat ℂ)) _).mp F.property

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The sheaf of sections of `K^m` as a module over the structure sheaf. -/
def canonicalPowerModule (m : ℤ) :
    SheafOfModules.{0} (holomorphicStructureSheaf E M) :=
  modulesOfVectorSheaf _ (canonicalPowerSheaf E M m)
    (act := fun U ↦ canonicalPowerHolomorphicModule (E := E) (M := ↥(unop U)) (m := m))
    (fun ⦃_ _⦄ i g s ↦ canonicalPowerRestrict_smul i.unop.le g s)

/-- The zeroth power is the unit module. -/
def canonicalPowerZeroIso :
    canonicalPowerModule E M 0 ≅ .unit (holomorphicStructureSheaf E M) :=
  (SheafOfModules.forget _).preimageIso
    (PresheafOfModules.isoMk
      (fun U ↦ (canonicalPowerZeroEquiv E ↥(unop U)).toModuleIso) (by
        intro U V i
        ext s
        rfl
      ))

theorem canonicalPowerZeroIso_hom_app (U : Opens M) (s : canonicalPower E U 0) :
    (canonicalPowerZeroIso E M).hom.val.app (op U) s = canonicalPowerZeroEquiv E U s := by
  change (((SheafOfModules.forget _).map (canonicalPowerZeroIso E M).hom).app (op U)) s = _
  simp only [canonicalPowerZeroIso, Functor.preimageIso_hom, Functor.map_preimage]
  rfl

theorem canonicalPowerZeroIso_inv_app (U : Opens M) (g : HolomorphicFunction E U) :
    (canonicalPowerZeroIso E M).inv.val.app (op U) g =
      (canonicalPowerZeroEquiv E U).symm g := by
  change (((SheafOfModules.forget _).map (canonicalPowerZeroIso E M).inv).app (op U)) g = _
  simp only [canonicalPowerZeroIso, Functor.preimageIso_inv, Functor.map_preimage]
  rfl

end ComplexGeometry
