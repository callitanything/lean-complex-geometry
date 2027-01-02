module

public import ComplexGeometry.LineBundle.Sheaf.Basic
public import ComplexGeometry.LineBundle.Canonical.Basic
import ComplexGeometry.Sheaf.Module.Rank.LocalUnit
public import ComplexGeometry.LineBundle.Frame.LocalFrame
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-!
# The locally free module of a line bundle

Trivialize on each of the given opens and identify the module of the
canonical cocycle with the original module of each signed power.
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

namespace LineCocycle

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] (L : LineCocycle E M ι)

/-- The local frame acts by multiplication on all smaller opens. -/
@[expose] def moduleOverIso (i : ι) :
    SheafOfModules.unit ((holomorphicStructureSheaf E M).over (L.domain i)) ≅
      L.moduleSheaf.over (L.domain i) :=
  (SheafOfModules.forget _).preimageIso
    (PresheafOfModules.isoMk
      (fun W ↦ (L.localCoeffEquiv (unop W).hom.le).symm.toModuleIso) (by
        intro A B j
        ext
        rfl
      ))

theorem moduleOverIso_inv_app (i : ι) {U : Opens M} (h : U ≤ L.domain i)
    (s : L.sectionsOn U) :
    (L.moduleOverIso i).inv.val.app (op (Over.mk (homOfLE h))) s = L.localCoeffEquiv h s := by
  change (((SheafOfModules.forget _).map (L.moduleOverIso i).inv).app
    (op (Over.mk (homOfLE h)))) s = _
  simp only [moduleOverIso, Functor.preimageIso_inv, Functor.map_preimage]
  rfl

theorem iSup_preferred_domain : (⨆ x : M, L.domain (L.indexAt x)) = ⊤ := by
  apply top_unique
  intro x _
  exact Opens.mem_iSup.mpr ⟨x, L.mem_domain x⟩

instance moduleSheafIsLocallyFree : L.moduleSheaf.IsLocallyFree := by
  exact isLocallyFree_of_localUnitIso L.iSup_preferred_domain (fun x ↦ L.moduleOverIso (L.indexAt x))

instance moduleSheafIsFiniteType : L.moduleSheaf.IsFiniteType := by
  exact isFiniteType_of_localUnitIso L.iSup_preferred_domain (fun x ↦ L.moduleOverIso (L.indexAt x))

end LineCocycle

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Sections over the open subset `U` of the line bundle `K_M ^ m`, for any integer `m`, as elements
of `canonicalPower E U m` on the open submanifold `U`. The isomorphism is linear over the
holomorphic functions on `U`. Both sides store the coefficient at `x` in the frame of the preferred
chart at `x`, and both directions keep this coefficient, by `canonicalLineEquivOn_apply` and
`canonicalLineEquivOn_symm_apply`. -/
@[expose] def canonicalLineEquivOn (m : ℤ) (U : Opens M) :
    ((canonicalLine E M).power m).sectionsOn U ≃ₗ[HolomorphicFunction E U]
      canonicalPower E U m where
  toFun s := ⟨s.val, (canonicalLine_sectionsOn E M m U) ▸ s.property⟩
  invFun s := ⟨s.val, (canonicalLine_sectionsOn E M m U).symm ▸ s.property⟩
  left_inv := by
    intro s
    rfl
  right_inv := by
    intro s
    rfl
  map_add' := by
    intro s t
    rfl
  map_smul' := by
    intro c s
    rfl

/-- The comparison `canonicalLineEquivOn` does not change the coefficient at any point. -/
@[simp]
theorem canonicalLineEquivOn_apply (m : ℤ) (U : Opens M)
    (s : ((canonicalLine E M).power m).sectionsOn U) (x : U) :
    (canonicalLineEquivOn E M m U s).val x = s.val x := rfl

/-- The inverse of `canonicalLineEquivOn` does not change the coefficient at any point. -/
@[simp]
theorem canonicalLineEquivOn_symm_apply (m : ℤ) (U : Opens M) (s : canonicalPower E U m) (x : U) :
    ((canonicalLineEquivOn E M m U).symm s).val x = s.val x := rfl

/-- The module of sections of the line bundle `K_M ^ m` is isomorphic to `canonicalPowerModule E M m`
for every integer `m`. On each open subset the isomorphism is `canonicalLineEquivOn`, which keeps
the coefficients. -/
@[expose] def canonicalLineModuleIso (m : ℤ) :
    ((canonicalLine E M).power m).moduleSheaf ≅ canonicalPowerModule E M m :=
  (SheafOfModules.forget _).preimageIso
    (PresheafOfModules.isoMk
      (fun U ↦ (canonicalLineEquivOn E M m (unop U)).toModuleIso) (by
        intro U V i
        ext
        rfl
      ))

/-- The comparison of canonical powers preserves the value of each section. -/
theorem canonicalLineModuleIso_hom_app (m : ℤ) (U : Opens M)
    (s : ((canonicalLine E M).power m).sectionsOn U) (x : U) :
    ((canonicalLineModuleIso E M m).hom.val.app (op U) s : canonicalPower E U m).val x = s.val x := by
  change (show canonicalPower E U m from
    (((SheafOfModules.forget _).map (canonicalLineModuleIso E M m).hom).app (op U)) s).val x = _
  simp only [canonicalLineModuleIso, Functor.preimageIso_hom, Functor.map_preimage]
  rfl

end ComplexGeometry
