module

import ComplexGeometry.Surface.MinimalModel.Sequence.FirstContraction
public import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownSequence
import ComplexGeometry.Fibration.Canonical.CanonicalEffectivity
import ComplexGeometry.Manifold.Canonical.Section.Descent
import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownComposition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Any partial sequence of point blow-downs can be continued to the given minimal model

The complementary sequence has a uniquely determined composite and length.
There is no compactness assumption when an effective positive canonical
power is supplied.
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

include hp

theorem factor_of_section (hy : IsMinimalSurface E Y) {m : ℕ} (hm : 0 < m)
    {s : ((canonicalLine E X).power (m : ℤ)).sections} (hs : s ≠ 0)
    (hq : IsBlowdownSequence E d q) :
    ∃ (k : ℕ) (r : Z → Y), n = k + d ∧ IsBlowdownSequence E k r ∧ r ∘ q = p := by
  induction hq generalizing n hX with
  | equiv φ =>
    exact ⟨n, p ∘ φ.symm, rfl, hp.comp_equiv φ.symm,
      funext fun x ↦ congrArg p (φ.symm_apply_apply x)⟩
  | @step X U Z _ _ _ _ _ _ _ _ _ _ _ _ k f g hf hg ih =>
    obtain ⟨l,r,hnl,hr,her⟩ := hp.factor_first_of_section hy hm hs hf
    have H := hf.isModificationOffFinite
    let := H.surjective.denseRange.preconnectedSpace H.holomorphic.continuous
    obtain ⟨u,hu⟩ := H.exists_nonzero_pluricanonicalSection hy.dimension.ge hs
    obtain ⟨k',t,hl,ht,het⟩ := ih hr hu
    exact ⟨k', t, by omega, ht, by rw [← comp_assoc, het, her]⟩

theorem existsUnique_factor_of_section (hy : IsMinimalSurface E Y) {m : ℕ} (hm : 0 < m)
    {s : ((canonicalLine E X).power (m : ℤ)).sections} (hs : s ≠ 0)
    (hq : IsBlowdownSequence E d q) :
    d ≤ n ∧ ∃! r : Z → Y, IsBlowdownSequence E (n - d) r ∧ r ∘ q = p := by
  obtain ⟨k,r,hk,hr,he⟩ := hp.factor_of_section hy hm hs hq
  have hl : n - d = k := by omega
  rw [hl]
  exact ⟨by omega,r,⟨hr,he⟩,fun t ht ↦ hq.surjective.injective_comp_right (ht.2.trans he.symm)⟩

omit hX in
theorem existsUnique_factor [CompactSpace X] [ConnectedSpace X]
    (hy : IsMinimalSurface E Y) (hk : kodairaDimension E X ≠ ⊥) (hq : IsBlowdownSequence E d q) :
    d ≤ n ∧ ∃! r : Z → Y, IsBlowdownSequence E (n - d) r ∧ r ∘ q = p := by
  obtain ⟨m,hm,s,hs⟩ := kodairaDimension_ne_bot_iff_exists_section.mp hk
  exact hp.existsUnique_factor_of_section hy hm hs hq

end IsBlowdownSequence

end ComplexGeometry
