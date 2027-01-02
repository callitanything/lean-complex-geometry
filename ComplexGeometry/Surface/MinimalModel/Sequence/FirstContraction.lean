module

import ComplexGeometry.Surface.MinimalModel.Sequence.ExchangeBlowdowns
import ComplexGeometry.Manifold.Canonical.Section.Descent
public import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownSequence
import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownComposition
import ComplexGeometry.Surface.MinimalModel.Sequence.PointBlowdownCurve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Factoring a map to a minimal surface through any first contraction

Induct on the length of the given sequence. When two different curves
are contracted first, exchange the two operations using their common
target and apply the induction hypothesis to the shorter sequence.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace IsBlowdownSequence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X Y Z : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℂ,E) ∞ Z] [T2Space Z]

  [FiniteDimensional ℂ E] [hX : PreconnectedSpace X]
  {p : X → Y} {q : X → Z} {n d : ℕ} (hp : IsBlowdownSequence E n p)

include hp in
theorem factor_first_of_section (hy : IsMinimalSurface E Y) {m : ℕ} (hm : 0 < m)
    {s : ((canonicalLine E X).power (m : ℤ)).sections} (hs : s ≠ 0)
    (hq : IsPointBlowdown E q) :
    ∃ (k : ℕ) (r : Z → Y), n = k + 1 ∧ IsBlowdownSequence E k r ∧ r ∘ q = p := by
  induction hp generalizing Z hX with
  | equiv φ =>
    obtain ⟨i,_,C,_⟩ := hq.exists_exceptional
    exact (hy.no_exceptional _ (C.comp_equiv hy.dimension φ)).elim
  | @step X U Y _ _ _ _ _ _ _ _ _ _ _ _ k f g hf hg ih =>
    let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq
      (by simp [Module.finrank_prod,hy.dimension])
    rcases hf.same_or_commute hq e (Int.natCast_pos.mpr hm) hs with
      ⟨φ,hφ,_⟩ | ⟨j,A,t,ht,he⟩
    · exact ⟨k,g ∘ φ,rfl,hg.comp_equiv φ,funext fun x ↦ congrArg g (hφ x)⟩
    have H := hf.isModificationOffFinite
    let := H.surjective.denseRange.preconnectedSpace H.holomorphic.continuous
    obtain ⟨u,hu⟩ := H.exists_nonzero_pluricanonicalSection hy.dimension.ge hs
    obtain ⟨l,r,hkl,hr,her⟩ := ih hy hu A.isPointBlowdown
    refine ⟨l+1,r ∘ t,by rw [hkl],hr.comp ht,?_⟩
    rw [comp_assoc,he,← comp_assoc,her]

end IsBlowdownSequence

end ComplexGeometry
