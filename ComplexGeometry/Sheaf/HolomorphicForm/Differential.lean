module

public import ComplexGeometry.Sheaf.HolomorphicForm.Basic
public import ComplexGeometry.Sheaf.HolomorphicForm.Exterior
public import ComplexGeometry.Sheaf.Cohomology.Scalar.OfModule
public import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# The holomorphic de Rham complex

The exterior derivative on sections commutes with restriction, so it is a
map of additive sheaves `Ωᵖ → Ωᵖ⁺¹`. It is linear over complex numbers but
not over holomorphic functions. The composition of two such maps is zero.
Exactness is not proved here.
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicForm

open HolomorphicDeRham (representative representative_apply representative_eventuallyEq)

open CategoryTheory Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {p : ℕ} {U V : Opens X} {x : X}

theorem eventually_regular (s : sections E p U) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, RegularAt (representative s.val) y := by
  filter_upwards [U.isOpen.eventually_mem hx] with y hy
  exact regular s hy

/-- The exterior derivative of a section. -/
@[expose] def derivative : sections E p U →ₗ[ℂ] sections E (p + 1) U where
  toFun s := ⟨fun y ↦ differential (representative s.val) y.val,fun _ hx ↦
    (regularAt_differential (eventually_regular s hx)).congr
      (representative_eventuallyEq (fun _ ↦ rfl) hx).symm⟩
  map_add' s t := sections_ext fun y ↦
    (differential_congr (representative_eventuallyEq (s := (s + t).val)
      (α := representative s.val + representative t.val) (fun z ↦ by
        rw [Pi.add_apply,representative_apply _ z.property,representative_apply _ z.property]
        rfl) y.property)).trans (differential_add (regular s y.property) (regular t y.property))
  map_smul' c s := sections_ext fun y ↦
    (differential_congr (representative_eventuallyEq (s := (c • s).val)
      (α := c • representative s.val) (fun z ↦ by
        rw [Pi.smul_apply,representative_apply _ z.property]
        rfl) y.property)).trans (differential_smul c _ y.val)

/-- At a point of the open set, the derivative is computed using a representative there. -/
theorem derivative_apply (s : sections E p U) (y : U) :
    (derivative s).val y = differential (representative s.val) y.val := rfl

/-- The value of the derivative only depends on the form near the point. -/
theorem derivative_eq_of_eventuallyEq (s : sections E p U) {α : X → E [⋀^Fin p]→L[ℂ] ℂ} (y : U)
    (h : representative s.val =ᶠ[𝓝 y.val] α) : (derivative s).val y = differential α y.val :=
  differential_congr h

/-- Exterior differentiation commutes with restriction. -/
theorem derivative_restrict (h : U ≤ V) (s : sections E p V) :
    derivative (restrict h s) = restrict h (derivative s) :=
  sections_ext fun y ↦ differential_congr (representative_eventuallyEq
    (fun z ↦ (representative_apply _ (h z.property)).symm) y.property)

/-- Applying the exterior derivative twice gives zero. -/
theorem derivative_derivative (s : sections E p U) : derivative (derivative s) = 0 :=
  sections_ext fun y ↦ (differential_congr
    (representative_eventuallyEq (fun _ ↦ rfl) y.property)).trans
      (differential_differential (eventually_regular s y.property))

variable (E X p)

/-- The exterior derivative as a map of additive sheaves. -/
@[expose] def derivativeMap : additiveSheaf (moduleSheaf E X p) ⟶ additiveSheaf (moduleSheaf E X (p + 1)) where
  hom := {
    app := fun U ↦ AddCommGrpCat.ofHom
      (derivative (E := E) (p := p) (U := unop U)).toAddMonoidHom
    naturality := by
      intro U V i
      ext s
      exact derivative_restrict i.unop.le (s : sections E p (unop U)) }

/-- The component of the additive sheaf map is exterior differentiation on sections. -/
theorem derivativeMap_app (U : Opens X) (s : sections E p U) :
    (derivativeMap E X p).hom.app (op U) s = derivative s := rfl

/-- Consecutive exterior derivatives give the zero map of additive sheaves. -/
theorem derivativeMap_comp : derivativeMap E X p ≫ derivativeMap E X (p + 1) = 0 := by
  ext U s
  exact derivative_derivative (s : sections E p (unop U : Opens X))

theorem compatible_derivativeMap : SheafScalars.Compatible (SheafScalars.ofModule (moduleSheaf E X p))
    (SheafScalars.ofModule (moduleSheaf E X (p + 1))) (derivativeMap E X p) := by
  intro c
  ext V s
  exact (derivative (E := E) (p := p) (U := (unop V : Opens X))).map_smul c s

/-- The holomorphic de Rham complex in all degrees. -/
@[expose] def holomorphicDeRhamComplex : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)) ℕ :=
  CochainComplex.of (fun p ↦ additiveSheaf (moduleSheaf E X p)) (derivativeMap E X) (derivativeMap_comp E X)

theorem holomorphicDeRhamComplex_d : (holomorphicDeRhamComplex E X).d p (p + 1) = derivativeMap E X p :=
  CochainComplex.of_d (fun p ↦ additiveSheaf (moduleSheaf E X p)) (derivativeMap E X) p

end ComplexGeometry.HolomorphicForm
