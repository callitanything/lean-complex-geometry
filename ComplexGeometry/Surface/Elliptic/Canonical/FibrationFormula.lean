module

public import ComplexGeometry.Surface.Elliptic.Canonical.BundleFormula
import ComplexGeometry.Surface.Elliptic.KodairaDimension.SectionPeriod
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Elliptic.KodairaDimension.Degree

/-!
# Applying the canonical bundle formula without auxiliary fiber data
-/

public noncomputable section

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

/-- The complete canonical bundle and direct-image formula for a relatively minimal elliptic
fibration on a compact preconnected Hausdorff surface over a compact connected Hausdorff curve. The chosen
regular fiber is used only in the proof. The model, surface, and curve are in `Type` as in the
higher direct image comparison. -/
theorem exists_elliptic_dual_formula :
    ∃ R : LineCocycle ℂ B B,
      Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage h.holomorphic) ∧
      structureEulerChar E X = -R.degree ∧
      R.homCanonical.degree = 2 * (curveGenus B : ℤ) - 2 + structureEulerChar E X ∧
      ∃ (φ : R.homCanonical.moduleSheaf ≅ (holomorphicPushforward h.holomorphic).obj (canonicalLine E X).moduleSheaf)
        (ψ : ((R.homCanonical.pullback h.holomorphic).tensor (multipleFiberLine h.holomorphic h.surjective)).Iso (canonicalLine E X)),
        ψ.toHomLine.sectionsEquiv (multipleFiberSection h.holomorphic h.surjective) = evaluationHom h.holomorphic φ.hom ∧
        (∀ b, HasProportionalFiberAt h.holomorphic (evaluationHom h.holomorphic φ.hom) b
          (multipleFiberCorrection h.holomorphic h.surjective b)) ∧
        ∀ k : ℕ, Nonempty ((roundedLine R.homCanonical (multipleFiberCorrection h.holomorphic h.surjective) k).moduleSheaf ≅
          (holomorphicPushforward h.holomorphic).obj ((canonicalLine E X).power k).moduleSheaf) ∧
          plurigenus E X k =
            finrank ℂ (roundedLine R.homCanonical (multipleFiberCorrection h.holomorphic h.surjective) k).sections := by
  obtain ⟨e,c,hd,hc,hg⟩ := h.exists_regularFiber
  obtain ⟨hs,R,hR,hχ,hdeg,φ,ψ,he,hprop,hP⟩ :=
    LineCocycle.exists_elliptic_dual_formula h.holomorphic h.dimension c hd hc hg hm
  exact ⟨R,hR,hχ,hdeg,φ,ψ,he,hprop,hP⟩

/-- For a relatively minimal elliptic fibration on a compact preconnected Hausdorff surface over
a compact connected Hausdorff curve, the first higher direct image gives the degree, canonical line,
and plurigenera. The model, surface, and curve are in `Type` as in the higher direct image. -/
theorem exists_canonical_formula :
    ∃ R : LineCocycle ℂ B B, Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage h.holomorphic) ∧
      structureEulerChar E X = -R.degree ∧
      R.homCanonical.degree = 2 * (curveGenus B : ℤ) - 2 + structureEulerChar E X ∧
      Nonempty (((R.homCanonical.pullback h.holomorphic).tensor
        (multipleFiberLine h.holomorphic h.surjective)).Iso (canonicalLine E X)) ∧
      ∀ k : ℕ, plurigenus E X k =
        finrank ℂ (roundedLine R.homCanonical (multipleFiberCorrection h.holomorphic h.surjective) k).sections := by
  obtain ⟨R,hR,hχ,hdeg,_,ψ,_,_,hP⟩ := h.exists_elliptic_dual_formula hm
  exact ⟨R,hR,hχ,hdeg,⟨ψ⟩,fun k ↦ (hP k).2⟩

theorem kodairaDimension_eq :
    kodairaDimension E X =
      if ellipticDegree h.holomorphic h.surjective < 0 then ⊥
      else if 0 < ellipticDegree h.holomorphic h.surjective then 1
      else if canonicalOrder E X ≠ 0 then 0 else ⊥ := by
  obtain ⟨e,c,hd,hc,hg⟩ := h.exists_regularFiber
  exact kodairaDimension_of_elliptic h.holomorphic e c hd hc hg hm h.surjective

end IsEllipticFibration

end ComplexGeometry
