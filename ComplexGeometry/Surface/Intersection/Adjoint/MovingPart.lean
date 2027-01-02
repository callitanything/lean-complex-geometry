module

import ComplexGeometry.Surface.Intersection.Adjoint.Orthogonal
import ComplexGeometry.Surface.Intersection.IsotropicPencil
import ComplexGeometry.LineBundle.Section.Compact
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Intersection.NonnegativeSystems
import ComplexGeometry.Surface.Intersection.ZeroMovingSquare

/-!
# Canonical degree after removing the common factor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}
  {d : finrank ℂ E = 2}
  {s : L.sections} {u : H.sections} (ha : algebraicDimension E M = 2)
  (hz : L.intersectionNumber d L = 0) (hk : (canonicalLine E M).intersectionNumber d L < 0)

include ha hz hk

/-- Every nonempty factor passing the curve test has negative canonical
degree, including a fixed factor if it satisfies that test. -/
theorem IsNefOnCurves.canonical_neg_of_factor_or_excess (h : L.IsNefOnCurves d)
    (g : H.IsNefOnCurves d) (hs : s ≠ 0) (hu : u ≠ 0) (hd : DividesSection u s)
    {x : M} (hx : u.val x = 0) :
    (canonicalLine E M).intersectionNumber d H < 0 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  have ht := L.dense_nonzero hs
  have ho := h.intersection_eq_zero_of_divides ht hd hz
  have hi := (g.fixed_part_intersections h ht hd hz).1
  exact canonical_neg_of_orthogonal_isotropic_or_excess ha hz hk hs ho hi hu hx

/-- Retain the chosen pair and the morphism restoring the fixed factor. -/
theorem IsNefOnCurves.exists_free_negative_factor_or_excess (h : L.IsNefOnCurves d)
    {t : L.sections} (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s) :
    (∃ (A : LineCocycle E M M) (p q : A.sections) (b : A.Hom L),
      b.mapSections q = s ∧ b.mapSections p = t ∧
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
      A.intersectionNumber d A = 0 ∧ A.intersectionNumber d (A.homLine L) = 0 ∧
      (A.homLine L).intersectionNumber d (A.homLine L) = 0 ∧
      (canonicalLine E M).intersectionNumber d A < 0) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  obtain ⟨A,p,q,b,hb,ht,hf,hq,hi,h₁,h₂,h₃⟩ := h.exists_free_pencil hz hs hn
  have hx : ∃ x, q.val x = 0 := by
    by_contra! he
    obtain ⟨c,hc⟩ := proportional_to_frame p q he
    exact hi c hc.symm
  obtain ⟨x,hx⟩ := hx
  have g := isNefOnCurves_of_pencil d (show (commonZeros p q).Finite by rw [hf]; simp)
  rcases h.canonical_neg_of_factor_or_excess ha hz hk g hs hq ⟨b,hb⟩ hx with hc | he
  · exact Or.inl ⟨A,p,q,b,hb,ht,hf,hq,hi,h₁,h₂,h₃,hc⟩
  exact Or.inr he

end ComplexGeometry.LineCocycle
