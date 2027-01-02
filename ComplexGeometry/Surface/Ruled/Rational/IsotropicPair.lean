module

import ComplexGeometry.Surface.Ruled.Rational.MovingPair
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Surface.Ruled.Rational.SectionJump
import ComplexGeometry.Surface.Ruled.Rational.SeparateValues

/-!
# Twisted pencils of fiber degree one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {d : finrank ℂ E = 2} {ι : Type} {F : LineCocycle E X ι}
variable {u : F.sections} {S : Set X}

theorem IsReducedSection.exists_twisted_pair_of_isotropic
    (hr : F.IsReducedSection u S) (hi : IsIrreducibleAnalyticSubset E S)
    (h : F.IsNefOnCurves d) (ha : algebraicDimension E X = 2)
    (hf : F.intersectionNumber d F = 0)
    (hk : (canonicalLine E X).intersectionNumber d F = -2)
    (hne : ¬ ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2)) :
    ∃ (A : LineCocycle E X X) (s : A.sections) (t : (F.tensor A).sections),
      F.intersectionNumber d A = 1 ∧ Dense {x | s.val x ≠ 0} ∧
      Dense {x | t.val x ≠ 0} ∧ (commonZeros s t).Finite := by
  obtain ⟨κ,A,hA,hj⟩ := h.exists_jump_of_isotropic ha hf hk hne
  obtain ⟨s,t,x,y,hx,hy,hs,ht,ht'⟩ := hr.exists_separated_on_of_jump hi.nonempty hj
  apply hr.exists_moving_pair hi h (L := F.tensor A) _ hx hy hs ht ht'
  rw [intersectionNumber_tensor_right,hf,hA,zero_add]

end ComplexGeometry.LineCocycle
