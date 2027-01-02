module

public import ComplexGeometry.Topology.Cohomology.Support.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Positivity.Finset

/-!
# Classes on a neighborhood of a retract

A retraction may be replaced by any continuous left inverse on the
same open set. Injectivity of restriction to the subspace is enough.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti Set

namespace ComplexGeometry.Singular.Supported

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {M : ModuleCat.{0} ℤ} {p : ℕ} {U : Set X}
  (f : C(Y, X)) (hU : range f ⊆ U) (r : C(U, Y))

def intoSubset : C(Y, U) :=
  ⟨fun y ↦ ⟨f y, hU (mem_range_self y)⟩, f.continuous.subtype_mk _⟩

def fromPoint {y : Y} (g : Supported {y} M p) : Supported (r ⁻¹' {y}) M p :=
  pullback r (fun _ h ↦ h) g

theorem forget_fromPoint (hr : Function.LeftInverse r (intoSubset f hU))
    (hi : Function.Injective (TopCat.singularCohomologyMap (R := integerCoefficients.{0})
      (k := ℤ) (M := M) (TopCat.ofHom (intoSubset f hU)) p))
    (a : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ M p)
    {y : Y} (g : Supported {y} M p)
    (hg : forget g = TopCat.singularCohomologyMap (TopCat.ofHom f) p a) :
    forget (fromPoint r g) =
      TopCat.singularCohomologyMap
        (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X))) p a := by
  have e : TopCat.ofHom (intoSubset f hU) ≫ TopCat.ofHom r = 𝟙 (TopCat.of Y) :=
    TopCat.ext hr
  apply hi
  unfold fromPoint
  erw [forget_pullback, ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
    e, TopCat.singularCohomologyMap_id, ConcreteCategory.id_apply,
    ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp]
  exact hg

theorem preimage_inter_range (hr : Function.LeftInverse r (intoSubset f hU)) (y : Y) :
    r ⁻¹' {y} ∩ Subtype.val ⁻¹' range f ⊆ {intoSubset f hU y} := by
  intro u hu
  obtain ⟨z, hz⟩ := hu.2
  have e : intoSubset f hU z = u := Subtype.ext hz
  have h : z = y := (hr z).symm.trans ((congrArg r e).trans hu.1)
  rw [← h, e]
  exact mem_singleton _

end ComplexGeometry.Singular.Supported
