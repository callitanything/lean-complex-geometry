module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.TorsionCurve
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.LineBundle.Chern.Basic
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Surface.Normalization.CompactNormalization
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Divisor.Hypersurface.Cohomology
import ComplexGeometry.LineBundle.Section.Compact
import ComplexGeometry.Surface.Normalization.SmoothNormalization
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.PicardGroup

/-!
# Adjoint sections from the restriction to a smooth curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  {ι κ : Type*} {F : LineCocycle E X ι} {T : LineCocycle E X κ}
  {s : F.sections} {S : Set X}

/-- A section on the normalization of a smooth reduced divisor yields an
adjoint section when the ambient line has no nonzero global sections. -/
theorem IsReducedSection.exists_adjoint_section_of_pullback
    (d : finrank ℂ E = 2) (hb : bettiNumber X 2 = 0)
    (hχ : structureEulerChar E X = 0) (hs : s ≠ 0) (hr : F.IsReducedSection s S)
    (hsm : IsSmoothHypersurface ℂ E S) (Y : CompactNormalization E S)
    (hT : Subsingleton T.sections) (hc : T.firstChern = 0)
    (hpos : 0 < finrank ℂ (T.pullback Y.holomorphic).sections) :
    ∃ u : ((F.homLine T).homLine (canonicalLine E X)).sections, u ≠ 0 := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod, d])
  have hd : IsDefiningSection s (range Y.map) := by
    rw [Y.isNormalization.range_eq]
    exact hr.isDefiningSection d hsm
  have he := Y.isNormalization.closedEmbedding_of_smooth hsm
  have hi := fun y ↦ Y.isNormalization.immersion y (hsm.slice _ (Y.isNormalization.mem y))
  have hdiv : 0 < finrank ℂ (moduleCohomology (divisorModule s T) 0) := by
    rw [(hd.divisorCohomologyEquiv T Y.holomorphic he hi 0).finrank_eq,
      (cohomologyZero _).finrank_eq]
    exact hpos
  exact exists_adjoint_section_of_subsingleton_restriction d hb hχ hs hT hc hdiv

/-- A trivial restriction to a nonempty smooth reduced divisor supplies an
adjoint section when the ambient line has no nonzero global sections. -/
theorem IsReducedSection.exists_adjoint_section_of_trivial_pullback
    (d : finrank ℂ E = 2) (hb : bettiNumber X 2 = 0)
    (hχ : structureEulerChar E X = 0) (hs : s ≠ 0) (hr : F.IsReducedSection s S)
    (hsm : IsSmoothHypersurface ℂ E S) (hS : S.Nonempty) (Y : CompactNormalization E S)
    (hT : Subsingleton T.sections) (hc : T.firstChern = 0)
    (ht : (T.pullback Y.holomorphic).IsTrivial) :
    ∃ u : ((F.homLine T).homLine (canonicalLine E X)).sections, u ≠ 0 := by
  obtain ⟨x,hx⟩ := hS
  have hx' : x ∈ range Y.map := by
    rw [Y.isNormalization.range_eq]
    exact hx
  obtain ⟨y,hy⟩ := hx'
  let : Nonempty Y.Source := ⟨y⟩
  have hpos : 0 < finrank ℂ (T.pullback Y.holomorphic).sections := by
    rw [ht.finrank_eq_one]
    decide
  exact hr.exists_adjoint_section_of_pullback d hb hχ hs hsm Y hT hc hpos

end ComplexGeometry.LineCocycle
