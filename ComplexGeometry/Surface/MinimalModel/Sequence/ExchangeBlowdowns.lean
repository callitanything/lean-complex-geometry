module

import ComplexGeometry.Surface.MinimalModel.Sequence.CommutingContractions
import ComplexGeometry.Surface.Exceptional.ExceptionalDisjoint
import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownComposition
public import ComplexGeometry.Surface.Contraction.Manifold
public import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownSequence
import ComplexGeometry.Surface.Blowup.Canonical.Modification
import ComplexGeometry.Surface.MinimalModel.Sequence.PointBlowdownCurve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Exchanging the first two point blow-downs

Either the two candidate first steps have the same fibers, or both can be
followed by one further step with the same composite from the original
surface. In the second case the common target is the contraction of the
image of the other curve.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

namespace IsPointBlowdown

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X Y Z : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℂ,E) ∞ Z] [T2Space Z]

  [FiniteDimensional ℂ E] [PreconnectedSpace X]
  {p : X → Y} {q : X → Z} (hp : IsPointBlowdown E p) (hq : IsPointBlowdown E q)

include hp hq in
theorem same_or_commute (e : E ≃L[ℂ] ℂ × ℂ) {m : ℤ} (hm : 0 < m)
    {s : ((canonicalLine E X).power m).sections} (hs : s ≠ 0) :
    (∃! φ : Z ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ Y, ∀ x, φ (q x) = p x) ∨
      ∃ (j : RiemannSphere → Y) (A : Contraction e j) (r : Z → A.Space),
        IsBlowdownSequence E 1 r ∧ r ∘ q = A.project ∘ p := by
  obtain ⟨i,_,C,_,hi⟩ := hp.exists_exceptional
  obtain ⟨j,_,D,_,hj⟩ := hq.exists_exceptional
  by_cases he : range i = range j
  · exact Or.inl (hp.existsUnique_equiv_of_same_curve hq hi hj he)
  have hd := C.disjoint_of_section D (PointBlowup.finrank_eq_two e) hm hs he
  obtain ⟨A,B,φ,hφ,_⟩ := hp.exists_commuting_square hq e hi hj C D hd
  exact Or.inr ⟨_, A, φ ∘ B.project,
    (IsBlowdownSequence.equiv φ).comp (.one B.isPointBlowdown), funext hφ⟩

end IsPointBlowdown

end ComplexGeometry
