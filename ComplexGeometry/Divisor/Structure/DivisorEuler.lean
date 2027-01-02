module

public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Divisor.Structure.DivisorModule
import Oka.CoherentMaps
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Sheaf.Cohomology.CohomologyBound
import ComplexGeometry.Sheaf.Cohomology.Euler.EulerExact

/-!
# Cohomology and the arithmetic genus of effective divisors
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
  (s : L.sections) (K : LineCocycle E M κ)

/-- Arithmetic genus on a compact surface, computed from the whole
structure module of the divisor. -/
def arithmeticGenus : ℤ := 1 - moduleEulerChar (divisorStructureModule s)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M]

theorem isCoherent_divisorModule : IsCoherent (divisorModule s K) :=
  Oka.Grauert.cokernel_coherent _ (L.homLine K).isCoherent.isFiniteType K.isCoherent

variable [CompactSpace M]

theorem finiteDimensional_divisorModule (q : ℕ) :
    FiniteDimensional ℂ (moduleCohomology (divisorModule s K) q) :=
  (isCoherent_divisorModule s K).finiteDimensional_cohomology q

theorem eventually_subsingleton_divisorModule :
    ∀ᶠ q in atTop, Subsingleton (moduleCohomology (divisorModule s K) q) :=
  (isCoherent_divisorModule s K).eventually_subsingleton_cohomology

variable {s}

theorem moduleEulerChar_divisorModule (hd : Dense {x | s.val x ≠ 0}) :
    moduleEulerChar (divisorModule s K) =
      K.holomorphicEulerChar - (L.homLine K).holomorphicEulerChar := by
  let S := divisorSequence s K
  have ha : IsCoherent S.X₁ := (L.homLine K).isCoherent
  have hb : IsCoherent S.X₂ := K.isCoherent
  have hc : IsCoherent S.X₃ := isCoherent_divisorModule s K
  have h := moduleEulerChar_add_of_shortExact (S := S) (shortExact_divisorSequence K hd) ha hb hc
  change K.holomorphicEulerChar = (L.homLine K).holomorphicEulerChar +
    moduleEulerChar (divisorModule s K) at h
  omega

theorem arithmeticGenus_eq (hd : Dense {x | s.val x ≠ 0}) :
    arithmeticGenus s = 1 - structureEulerChar E M + (L.power (-1)).holomorphicEulerChar := by
  rw [arithmeticGenus, divisorStructureModule, moduleEulerChar_divisorModule _ hd,homLine,
    (L.power (-1)).tensorTrivial.holomorphicEulerChar_eq,structureEulerChar]
  ring

theorem arithmeticGenus_eq_of_ne_zero [PreconnectedSpace M] (hs : s ≠ 0) :
    arithmeticGenus s = 1 - structureEulerChar E M + (L.power (-1)).holomorphicEulerChar :=
  arithmeticGenus_eq (L.dense_nonzero hs)

end LineCocycle

end ComplexGeometry
