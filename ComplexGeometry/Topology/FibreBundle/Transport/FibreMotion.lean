module

public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomeomorph
public import Mathlib.Analysis.Complex.Basic

/-!
# Continuous parametrizations along a map from the complex plane
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]

/-- A fixed model for the fibres over a parametrized family of points. -/
structure FibreMotion (p : X → B) (u : ℂ → B) (F : Type) [TopologicalSpace F] where
  toContinuousMap : C(ℂ × F, X)
  projects : ∀ z x, p (toContinuousMap (z,x)) = u z
  iso : ∀ z, IsHomeomorph (fun x : F ↦
    (⟨toContinuousMap (z,x), projects z x⟩ : ↥(p ⁻¹' {u z})))

namespace FibreMotion

variable {p : X → B} {u : ℂ → B} (T : FibreMotion p u F)

/-- The map into the original fibre at a return time. -/
def atReturn (z : ℂ) (h : u z = u 0) : C(F, ↥(p ⁻¹' {u 0})) :=
  ⟨fun x ↦ ⟨T.toContinuousMap (z,x), (T.projects z x).trans h⟩,
   (T.toContinuousMap.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

/-- At each return time, the pullback on rational first cohomology at a common
positive multiple agrees with the initial pullback whenever the multiple is also a return time. -/
def HasFinitePeriods : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ w : ℂ, u w = u 0 → ∀ h : u (n * w) = u 0,
    RationalCohomology.pullback (T.atReturn (n * w) h) 1 =
      RationalCohomology.pullback (T.atReturn 0 rfl) 1

end FibreMotion
end ComplexGeometry
