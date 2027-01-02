module
import ComplexGeometry.Surface.Elliptic.Multiple.ThreeValues
import ComplexGeometry.Curve.Sphere.Branched.SphericalThreeValues
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberList
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity

/-! # Matching a spherical map to three multiple fibers -/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open RiemannSphere TauCeti.RiemannSurface
open scoped RiemannSphere

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] (hs : Surjective p)

/-- The spherical map has exactly the fiber multiplicities at every image point. -/
theorem exists_matched_spherical_three_map (hg : curveGenus B = 0) (k j : ℕ)
    (hperm : (multipleFiberList hp hs).Perm [2,k,j])
    (hkj : (k = 2 ∧ 2 ≤ j) ∨ (k = 3 ∧ (j = 3 ∨ j = 4 ∨ j = 5))) :
    ∃ q : RiemannSphere → B, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q ∧ IsClosedMap q ∧
      Surjective q ∧ (∀ y, (q ⁻¹' {y}).Finite) ∧
      ∀ x, localMultiplicity q x = fiberMultiplicity hp hs (q x) := by
  obtain ⟨a,b,c,hab,hac,hbc,hm⟩ := exists_three_multiple_values_of_perm hp hs 2 k j hperm
  obtain ⟨q,hq,hclosed,hqs,hqf,horder⟩ :=
    exists_threeValueMap_of_spherical_orders hg a b c hab hac hbc k j hkj
  refine ⟨q,hq,hclosed,hqs,hqf,?_⟩
  intro x
  rw [horder x, hm (q x)]
end ComplexGeometry
