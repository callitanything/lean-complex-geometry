module

import ComplexGeometry.Fibration.Sphere.Edge.EdgeFrame
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Coefficient.Map.CoefficientFirstToHolomorphic
public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame
public import ComplexGeometry.Surface.Elliptic.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Curve.Topology.CurveBetti
import ComplexGeometry.Fibration.Sphere.Period.IntegralComparison
import ComplexGeometry.Fibration.Sphere.Period.IntegralSection
import ComplexGeometry.LineBundle.Log.Period.IntegralTubes
import ComplexGeometry.Surface.Elliptic.Classification.FiberChernTorsion
import ComplexGeometry.Surface.Elliptic.Classification.GenusZeroVanishing
import ComplexGeometry.Surface.Fibration.DirectImage.FirstImageLine

/-!
# An integral frame in the holomorphic first image over a rational base
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open DirectImage
open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (f : IsEllipticFibration E p)
  (ha : algebraicDimension E X ≤ 1) (hχ : structureEulerChar E X = 0)

include f ha hχ

/-- One non-torsion holomorphic fiber line with torsion Chern class suffices.
No vanishing of the second Betti number is needed. -/
theorem exists_integralFirstFrame_of_euler_zero :
    ∃ γ : integralFirstSections (⟨p,f.holomorphic.continuous⟩ : C(X,RiemannSphere)) ⊤,
      HolomorphicModule.IsFrame (holomorphicFirstDirectImage f.holomorphic) (U := ⊤)
        (moduleCohomologyZero _ (integralFirstToHolomorphic f.holomorphic γ)) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  have hb := (curveGenus_eq_zero_iff_sphere RiemannSphere).mpr ⟨Diffeomorph.refl _ _ _⟩
  let b := Classical.choice f.nonempty
  obtain ⟨n,β,_,hβ,he⟩ := exists_ne_zero_exponential_fiber f.holomorphic b ha
    f.connected f.dimension ((f.subsingleton_second_iff_of_genus_zero hb).mpr (by omega))
  rw [← PicardGroup.pullback_picardClass,← map_pow] at he
  have hloc := PicardGroup.locallyFromCoefficients_of_exponentialClass f.holomorphic he
  obtain ⟨γ,hγ,_⟩ := hloc.existsUnique_integralSection_sphere f.holomorphic f.surjective
    (fun c _ ↦ (f.connected c).isPreconnected) hβ
  have hed := integralFirstToHolomorphic_eq_edge_sphere f.holomorphic f.surjective
    (fun c _ ↦ (f.connected c).isPreconnected) γ β (fun c _ ↦ (hγ c).2.2)
  obtain ⟨e,c,hd,hc,hg⟩ := f.exists_regularFiber
  obtain ⟨H⟩ := nonempty_firstImage_frameCover f.holomorphic f.proper e c hd hc hg
  refine ⟨γ,?_⟩
  rw [hed]
  exact isFrame_edge_of_restriction_ne_zero f.holomorphic H β fun a ↦ (hγ a).2.1

end ComplexGeometry.IsEllipticFibration
