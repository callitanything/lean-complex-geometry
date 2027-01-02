module

public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.Sheaf.Cohomology.Scalar.OfModule
public import ComplexGeometry.Sheaf.HolomorphicDeRham.Cotangent
public import ComplexGeometry.Surface.OneForm.DeRham.ChartChange
import ComplexGeometry.Surface.OneForm.DeRham.ExteriorLinearity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The exterior differential with values in the canonical module
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicDeRham

open CategoryTheory Opposite Module

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U V : Opens X} {x : X}
  [FiniteDimensional ℂ E] (e : Basis (Fin 2) ℂ E)

/-- On a surface, the exterior derivative of a covector section in the given basis. -/
@[expose] def exteriorSection (s : sections E U) : (canonicalLine E X).sectionsOn U := by
  refine ⟨fun y ↦ differential e (representative s.val) y.val, ?_⟩
  apply ((canonicalLine E X).restrict U).mem_sections_iff_at_index.mpr
  intro y
  exact (contMDiffAt_subtype_iff (x := y)).mpr
    (differential_regular e (eventually_regular s y.property) (mem_chart_source E y.val))

theorem exteriorSection_add (s t : sections E U) :
    exteriorSection e (s + t) = exteriorSection e s + exteriorSection e t := by
  apply Subtype.ext
  funext y
  refine (differential_congr e (show representative (s + t).val =ᶠ[𝓝 y.val]
    representative s.val + representative t.val from ?_)).trans
    (differential_add e (regular s y.property) (regular t y.property))
  filter_upwards [U.isOpen.eventually_mem y.property] with z hz
  rw [Pi.add_apply,representative_apply _ hz,representative_apply _ hz,representative_apply _ hz]
  rfl

theorem exteriorSection_smul (c : ℂ) (s : sections E U) :
    exteriorSection e (c • s) = c • exteriorSection e s := by
  apply Subtype.ext
  funext y
  refine (differential_congr e (show representative (c • s).val =ᶠ[𝓝 y.val]
    c • representative s.val from ?_)).trans (differential_smul e c (regular s y.property))
  filter_upwards [U.isOpen.eventually_mem y.property] with z hz
  rw [Pi.smul_apply,representative_apply _ hz,representative_apply _ hz]
  rfl

variable (X)

/-- Second differential of the holomorphic de Rham sequence, with
coefficients measured in the canonical frames of the given basis. -/
@[expose] def d₁ : additiveSheaf (cotangent E X) ⟶ additiveSheaf (canonicalLine E X).moduleSheaf where
  hom := {
    app := fun U ↦ AddCommGrpCat.ofHom {
      toFun := fun s ↦ exteriorSection e (U := unop U) s
      map_add' := exteriorSection_add e
      map_zero' := by
        have he := exteriorSection_add e (0 : sections E (unop U)) 0
        rw [zero_add] at he
        exact (add_left_cancel (he.symm.trans (add_zero _).symm))
    }
    naturality := by
      intro U V i
      ext s
      change exteriorSection e (restrict i.unop.le s) =
        (canonicalLine E X).restrictSections i.unop.le (exteriorSection e s)
      apply Subtype.ext
      funext y
      exact differential_congr e (representative_restrict
        (s : sections E (unop U)).val i.unop.le y.property)
  }

theorem compatible_d₁ : SheafScalars.Compatible
    (SheafScalars.ofModule (cotangent E X))
    (SheafScalars.ofModule (canonicalLine E X).moduleSheaf) (d₁ X e) := by
  intro c
  ext V s
  exact exteriorSection_smul e c (s : sections E (unop V))

end ComplexGeometry.HolomorphicDeRham
