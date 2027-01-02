module

public import ComplexGeometry.Fibration.DirectImage.App
public import ComplexGeometry.Fibration.Residue.Pairing.PairingLifts
public import ComplexGeometry.Surface.Residue.Horizontal.HorizontalTrace
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeProper
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup

/-!
# The local pairing on the two image lines
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Oka.Grauert.Locality Oka.Stein.Open
open LineCocycle HolomorphicOpen

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {ι κ : Type*} {A : LineCocycle ℂ B ι} {R : LineCocycle ℂ B κ}
  (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
  (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)

/-- A local map of image lines computed from principal parts on a smooth
horizontal curve. The section lives on an open of the original base. -/
structure LocalResiduePairing where
  U : Opens B
  W : Opens U
  D : Set (fiberTube hp.continuous U)
  horizontal : IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D
  s : A.sectionsOn U
  frame : ∀ y, s.val y ≠ 0
  epi : Epi ((resF W _).map (horizontal.boundary (contMDiff_tubeProjection hp U)))
  u : (A.homLine (R.homLine (canonicalLine ℂ B))).sectionsOn (up U W)
  ne_zero : ∀ y, u.val y ≠ 0
  pairing : IsFirstPairing hp ρ s (horizontal.boundary (contMDiff_tubeProjection hp U))
    (horizontal.trace (contMDiff_tubeProjection hp U) e
      (isProperMap_tubeProjection hp.continuous hpr U)
      (canonicalOpenEquiv E (fiberTube hp.continuous U) (directApp hp φ.hom U s))) u

end ComplexGeometry
