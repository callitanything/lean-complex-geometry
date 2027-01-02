module

import ComplexGeometry.Analysis.PuncturedSpace.HopfVanishing
import ComplexGeometry.Manifold.Canonical.Section.Pullback
import ComplexGeometry.Manifold.Canonical.Coordinates.TopForm
public import ComplexGeometry.Analysis.PuncturedSpace.Hopf
public import ComplexGeometry.Manifold.Canonical.Coordinates.Basic
public import ComplexGeometry.Manifold.Canonical.Section.Power
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Vanishing on a manifold with a contracting deck transformation

The projection may be assigned any value at zero. Only its restriction off the
puncture is required to be a surjective local biholomorphism. We need a single
contracting symmetry of this projection, with no cyclicity condition on the full group.
-/

public section

open Function Module Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {π : E → M} {A : E → E}

/-- All positive plurigenera vanish for a manifold covered by punctured space
with a holomorphic contraction acting over the identity. -/
theorem canonicalPower_eq_bot_of_contracting_cover
    (hd : 2 ≤ finrank ℂ E)
    (hπ : IsLocalDiffeomorphOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π {0}ᶜ)
    (hsurj : SurjOn π {0}ᶜ univ) (hA : Differentiable ℂ A)
    (hAm : MapsTo A {0}ᶜ {0}ᶜ) (hAc : ShrinksUnitBall A)
    (hdeck : EqOn (π ∘ A) π {0}ᶜ) {m : ℕ} (hm : 0 < m) :
    canonicalPower E M (m : ℤ) = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  have hopen : IsOpen ({0}ᶜ : Set E) := isClosed_singleton.isOpen_compl
  have hp := differentiableOn_pullbackCoeff (m := m) hopen hπ.contMDiffOn hf
  have hzero : EqOn (pullbackCoeff π m f) 0 {0}ᶜ := by
    apply eq_zero_of_invariant_positive_power hd hA hAm hAc hm hp
    intro x hx
    have hxn := mem_compl_singleton_iff.mpr hx
    exact pullbackCoeff_invariant π m f (hA x) (hπ ⟨A x, hAm hxn⟩).contMDiffAt
      (hdeck.eventuallyEq_of_mem (hopen.mem_nhds hxn))
  funext y
  obtain ⟨x, hx, rfl⟩ := hsurj (mem_univ y)
  exact (pullbackCoeff_eq_zero_iff (hπ ⟨x, hx⟩)).mp (hzero hx)

/-- In particular every genuine holomorphic top form on such a manifold is zero. -/
theorem canonicalSection_eq_zero_of_contracting_cover
    (hd : 2 ≤ finrank ℂ E)
    (hπ : IsLocalDiffeomorphOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π {0}ᶜ)
    (hsurj : SurjOn π {0}ᶜ univ) (hA : Differentiable ℂ A)
    (hAm : MapsTo A {0}ᶜ {0}ᶜ) (hAc : ShrinksUnitBall A)
    (hdeck : EqOn (π ∘ A) π {0}ᶜ) (s : CanonicalSection E M) :
    s = 0 := by
  have h : canonicalPower E M 1 = ⊥ :=
    canonicalPower_eq_bot_of_contracting_cover hd hπ hsurj hA hAm hAc hdeck Nat.one_pos
  let e := CanonicalSection.coordinates (M := M) (finBasis ℂ E)
  apply e.injective
  rw [map_zero]
  apply Subtype.ext
  exact (Submodule.eq_bot_iff _).mp h _ (e s).property

end ComplexGeometry
