module

import ComplexGeometry.Surface.Elliptic.Canonical.ChangeOfPresentation
import ComplexGeometry.Surface.Elliptic.DirectImage.ImageDuality
import ComplexGeometry.Surface.Fibration.DirectImage.FirstImageDegree
public import ComplexGeometry.Fibration.Canonical.ProportionalFiber
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLine
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Surface.Elliptic.Fibers
public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberCorrection
import ComplexGeometry.Fibration.Connected.SingleRegularFiber
import ComplexGeometry.Surface.Fibration.DirectImage.FirstImageLine

/-!
# Canonical bundle formula in terms of the first higher direct image
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CategoryTheory CurveDivisor

/-- The dual of a line bundle tensored with the canonical line of the base curve. -/
abbrev LineCocycle.homCanonical {B κ : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ) ∞ B] (R : LineCocycle ℂ B κ) :=
  R.homLine (canonicalLine ℂ B)

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (d : finrank ℂ E = 2) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFiberAtlas e hp c hd).genus = 1)
  (hg' : (regularCurveFiberAtlas d hp c hd).genus = 1) (hm : IsRelativelyMinimal E p)

include hc hm

include hg in
/-- The canonical bundle formula for every presentation of the first
higher direct image of the structure sheaf. -/
theorem LineCocycle.elliptic_formula_of_firstImage {κ : Type*} {R : LineCocycle ℂ B κ}
    (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp) (hs : Surjective p) :
    let A := R.homLine (canonicalLine ℂ B)
    ∃ (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
      (ψ : ((A.pullback hp).tensor (multipleFiberLine hp hs)).Iso (canonicalLine E X)),
      ψ.toHomLine.sectionsEquiv (multipleFiberSection hp hs) = evaluationHom hp φ.hom ∧
      (∀ b, HasProportionalFiberAt hp (evaluationHom hp φ.hom) b
        (multipleFiberCorrection hp hs b)) ∧
      ∀ k : ℕ, Nonempty ((roundedLine A (multipleFiberCorrection hp hs) k).moduleSheaf ≅
        (holomorphicPushforward hp).obj ((canonicalLine E X).power k).moduleSheaf) ∧
        plurigenus E X k =
          finrank ℂ (roundedLine A (multipleFiberCorrection hp hs) k).sections := by
  obtain ⟨φ⟩ := elliptic_canonicalImage_of_firstImage hp hp.continuous.isProperMap e c hd hc hg ρ
  exact ⟨φ,elliptic_formula_of_directImage hp e c hd hc hg hm φ hs⟩

include hg' in
/-- Canonical line, all direct images of its nonnegative powers, and all
plurigenera in terms of the first higher direct image and the geometric
multiple fibers. The fibration is relatively minimal and the specified regular fiber is connected
and has genus one in the dimension-based curve atlas. The base is a compact connected Hausdorff
curve and the total space is a compact preconnected Hausdorff surface. The model, surface, and curve are in `Type` as in the higher direct
image comparison. -/
theorem LineCocycle.exists_elliptic_dual_formula :
    ∃ (hs : Surjective p) (R : LineCocycle ℂ B B),
      Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage hp) ∧
      structureEulerChar E X = -R.degree ∧
      R.homCanonical.degree = 2 * (curveGenus B : ℤ) - 2 + structureEulerChar E X ∧
      ∃ (φ : R.homCanonical.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
        (ψ : ((R.homCanonical.pullback hp).tensor (multipleFiberLine hp hs)).Iso (canonicalLine E X)),
        ψ.toHomLine.sectionsEquiv (multipleFiberSection hp hs) = evaluationHom hp φ.hom ∧
        (∀ b, HasProportionalFiberAt hp (evaluationHom hp φ.hom) b
          (multipleFiberCorrection hp hs b)) ∧
        ∀ k : ℕ, Nonempty ((roundedLine R.homCanonical (multipleFiberCorrection hp hs) k).moduleSheaf ≅
          (holomorphicPushforward hp).obj ((canonicalLine E X).power k).moduleSheaf) ∧
          plurigenus E X k =
            finrank ℂ (roundedLine R.homCanonical (multipleFiberCorrection hp hs) k).sections := by
  let e : E ≃ₗ[ℂ] ℂ × ℂ := LinearEquiv.ofFinrankEq E (ℂ × ℂ)
    (by simpa [finrank_prod] using d)
  have hg : (regularFiberAtlas e hp c hd).genus = 1 := hg'
  have hpr := hp.continuous.isProperMap
  have hconn (b : B) := (isPathConnected_fiber_of_one_regularFiber hp hpr hd hc b).isConnected
  have hs : Surjective p := fun b ↦ (hconn b).nonempty
  obtain ⟨R,⟨ρ⟩⟩ := exists_firstImageLine_of_genus_one hp hpr e c hd hc hg
  exact ⟨hs,R,⟨ρ⟩,structureEulerChar_eq_neg_degree_firstImage hp hpr hconn d ρ,
    degree_firstImage_hom_canonicalLine hp hpr hconn d ρ,
    elliptic_formula_of_firstImage hp e c hd hc hg hm ρ hs⟩

end ComplexGeometry
