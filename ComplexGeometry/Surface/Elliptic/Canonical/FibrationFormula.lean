module

public import ComplexGeometry.Surface.Elliptic.RegularFibre
public import ComplexGeometry.Surface.Elliptic.Canonical.BundleFormula
public import ComplexGeometry.Surface.Elliptic.KodairaDimension.SectionPeriod

/-!
# Applying the canonical bundle formula without auxiliary fibre data
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CategoryTheory CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B}

variable [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  (h : IsEllipticFibration E p) (hm : IsRelativelyMinimal E p)

namespace IsEllipticFibration

include hm

/-- The same first higher direct image gives the degree, the canonical line
and the dimensions of the sections of all its nonnegative powers. -/
theorem exists_canonical_formula :
    ∃ R : LineCocycle ℂ B B, Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage h.holomorphic) ∧
      structureEulerChar E X = -R.degree ∧
      let A := R.homLine (canonicalLine ℂ B)
      A.degree = 2 * (curveGenus B : ℤ) - 2 + structureEulerChar E X ∧
      Nonempty (((A.pullback h.holomorphic).tensor
        (multipleFibreLine h.holomorphic h.surjective)).Iso (canonicalLine E X)) ∧
      ∀ k : ℕ, plurigenus E X k =
        finrank ℂ (roundedLine A (multipleFibreCorrection h.holomorphic h.surjective) k).sections := by
  obtain ⟨e,c,hd,hc,hg⟩ := h.exists_regularFibre
  obtain ⟨_,R,hR,hχ,hdeg,_,ψ,_,_,hP⟩ :=
    exists_elliptic_dual_formula h.holomorphic e c hd hc hg hm
  exact ⟨R,hR,hχ,hdeg,⟨ψ⟩,fun k ↦ (hP k).2⟩

theorem kodairaDimension_eq :
    kodairaDimension E X =
      if ellipticDegree h.holomorphic h.surjective < 0 then ⊥
      else if 0 < ellipticDegree h.holomorphic h.surjective then 1
      else if canonicalOrder E X ≠ 0 then 0 else ⊥ := by
  obtain ⟨e,c,hd,hc,hg⟩ := h.exists_regularFibre
  exact kodairaDimension_of_elliptic h.holomorphic e c hd hc hg hm h.surjective

end IsEllipticFibration

end ComplexGeometry
