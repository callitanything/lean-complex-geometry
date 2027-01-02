module

import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
public import ComplexGeometry.LineBundle.Picard.Basic
public import ComplexGeometry.LineBundle.Cohomology.Basic
public import ComplexGeometry.Sheaf.Cohomology.Euler.ModuleEulerChar
import ComplexGeometry.Sheaf.Cohomology.CohomologyBound

/-!
# Holomorphic Euler characteristics of lines and of the structure sheaf
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι} {K : LineCocycle E M κ}

/-- The holomorphic Euler characteristic of a line on a compact manifold. -/
def holomorphicEulerChar (L : LineCocycle E M ι) : ℤ := moduleEulerChar L.moduleSheaf

theorem holomorphicEulerChar_def (L : LineCocycle E M ι) :
    L.holomorphicEulerChar =
      ∑ᶠ q : ℕ, (-1 : ℤ) ^ q * Module.finrank ℂ (L.cohomology q) := rfl

theorem Iso.holomorphicEulerChar_eq (e : L.Iso K) :
    L.holomorphicEulerChar = K.holomorphicEulerChar :=
  moduleEulerChar_eq_of_iso e.moduleIso

theorem holomorphicEulerChar_eq_of_picardClass (h : L.picardClass = K.picardClass) :
    L.holomorphicEulerChar = K.holomorphicEulerChar :=
  ((L.picardClass_eq_iff K).mp h).some.holomorphicEulerChar_eq

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [CompactSpace M]

theorem eventually_subsingleton_cohomology (L : LineCocycle E M ι) :
    ∀ᶠ q in atTop, Subsingleton (L.cohomology q) :=
  L.isCoherent.eventually_subsingleton_cohomology

theorem eventually_holomorphicEulerChar_eq_sum (L : LineCocycle E M ι) :
    ∀ᶠ n in atTop, L.holomorphicEulerChar =
      ∑ q ∈ Finset.range n, (-1 : ℤ) ^ q * Module.finrank ℂ (L.cohomology q) :=
  L.isCoherent.eventually_eulerChar_eq_sum

end LineCocycle

/-- The Euler characteristic of the structure sheaf. -/
def structureEulerChar (E : Type*) (M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] : ℤ :=
  (LineCocycle.trivial E M).holomorphicEulerChar

end ComplexGeometry
