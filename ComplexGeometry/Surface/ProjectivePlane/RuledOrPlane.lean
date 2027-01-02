module

import ComplexGeometry.Surface.Blowup.Pencil.AnticanonicalExcess
import ComplexGeometry.Surface.ProjectivePlane.NonNef
public import ComplexGeometry.LineBundle.Root.Local
public import ComplexGeometry.Manifold.FiberBundle.Basic
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.Basic
public import ComplexGeometry.Surface.ProjectivePlane.Charts
import ComplexGeometry.Surface.MinimalModel.CurveCriterion

/-!
# Reduction of the negative canonical intersection case to cohomology comparisons
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

open scoped ENat RiemannSphere ProjectivePlane

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}

/-- A minimal surface with a negative canonical intersection admits a
holomorphic sphere bundle structure or is the projective plane, unless a
cohomological dimension bound fails. The last alternative keeps the
minimal model of a connected double cover explicit. -/
theorem rational_bundle_or_plane_or_obstruction (hm : IsMinimalSurface E M)
    (hn : ¬ (canonicalLine E M).IsNefOnCurves d) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : M → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
    Nonempty (M ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) ∨
    firstBettiNumber M + 1 < ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ∨
    (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E M M) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases rational_bundle_or_plane_or_pencil hm hn with hr | hi | h | he
  · exact Or.inl hr
  · exact Or.inr (Or.inl hi)
  · obtain ⟨h,⟨h₁,h₂,hq,_⟩,H,hu,hp,_,hK,_,hf,_⟩ := h
    have ha := (hm.dimensions_of_not_canonical_nef hn).1
    exact Or.inr (Or.inr (Or.inr (Or.inl
      (PointBlowup.line_excess_of_anticanonical_pencil ha h h₁ h₂ hq hu hp hK hf))))
  · exact Or.inr (Or.inr he)

end ComplexGeometry
