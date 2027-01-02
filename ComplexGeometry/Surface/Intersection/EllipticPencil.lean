module

import ComplexGeometry.Surface.Intersection.IsotropicPencil
import ComplexGeometry.Surface.Intersection.PencilFactor
public import ComplexGeometry.LineBundle.Meromorphic.PencilMap
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Intersection.ZeroMovingSquare

/-!
# Elliptic fibrations from systems of square and canonical degree zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle RiemannSphere

open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable (d : finrank ℂ E = 2) (hK : (canonicalLine E M).IsNefOnCurves d)
  {ι : Type*} {L : LineCocycle E M ι} (hL : (canonicalLine E M).intersectionNumber d L = 0)
variable (h : L.IsNefOnCurves d) (hz : L.intersectionNumber d L = 0)

include hK hL h hz

/-- Any prescribed independent pair in the system gives an elliptic
fibration. Its connected factor can have a base of positive genus. -/
theorem exists_elliptic_factor_of_isotropic_pencil {u v : L.sections} (hv : v ≠ 0)
    (hn : ∀ c : ℂ, u ≠ c • v) :
    ∃ (A : LineCocycle E M M) (s t : A.sections) (a : A.Hom L)
      (h : commonZeros s t = ∅), a.mapSections s = u ∧ a.mapSections t = v ∧
      ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
        (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
        (p : M → B) (r : B → RiemannSphere), IsEllipticFibration E p ∧
        ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ r ∧ r ∘ p = pencilMap s t h ∧ Surjective r ∧
        IsProperMap r ∧ ∀ z, (r ⁻¹' {z}).Finite := by
  obtain ⟨A, s, t, a, h₁, h₂, hf, ht, hst, _⟩ := h.exists_free_pencil hz hv hn
  have ha := hK.intersection_eq_zero_of_divides (L.dense_nonzero hv)
    (u := t) ⟨a, h₁⟩ hL
  exact ⟨A, s, t, a, hf, h₂, h₁,
    exists_elliptic_factor_of_canonical_degree_zero d hK ha s t hf ht hst⟩

theorem isEllipticSurface_of_isotropic_system (hr : 1 < finrank ℂ L.sections) :
    IsEllipticSurface E M := by
  obtain ⟨u, v, hv, hn⟩ := exists_independent_sections_of_one_lt_finrank hr
  obtain ⟨_, _, _, _, _, _, _, B, top, chart, man, hT, hB, hC, hN, p, _, hp, _⟩ :=
    exists_elliptic_factor_of_isotropic_pencil d hK hL h hz hv hn
  exact ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance, d⟩,
    B, top, chart, man, hT, hB, hC, hN, p, hp⟩

end ComplexGeometry
