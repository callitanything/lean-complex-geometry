module

import ComplexGeometry.Surface.Contraction.Manifold
import ComplexGeometry.Topology.Excision.CollapseExcision
import ComplexGeometry.Fibration.Tube.Disc.TubeHomotopy
public import ComplexGeometry.Surface.Contraction.CurveContraction
public import ComplexGeometry.Topology.Orientation.Product.RelativeTransport

/-!
# The contraction induces an isomorphism on relative singular homology
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

open PointBlowup

open CategoryTheory Limits AlgebraicTopology

universe u v w

namespace Contraction

variable {E : Type*} {X : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {i : RiemannSphere → X}
  {e : E ≃L[ℂ] ℂ × ℂ} (D : Contraction e i)

def projection : C(X,D.Space) := ⟨D.project,D.continuous⟩

theorem mapsTo_curve : MapsTo D.projection (range i) {D.center} :=
  fun _ ↦ D.project_eq_center.mpr

abbrev relativeMap :
    TopPair.ofSubset (X := TopCat.of X) (range i) ⟶
      TopPair.ofSubset (X := TopCat.of D.Space) {D.center} :=
  Singular.subsetHom D.projection D.mapsTo_curve

variable [T2Space X]

private theorem isOpenEmbedding_off : Topology.IsOpenEmbedding (fun x : ↥((range i)ᶜ) ↦ D.projection x) :=
  D.outside.symm.isOpenEmbedding_restrict

variable [IsManifold 𝓘(ℂ,E) ∞ X]

theorem isIso_relativeMap [SecondCountableTopology X] {A : Type u} [Category.{v} A]
    [HasCoproducts.{w} A] [Abelian A] (R : A) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap D.relativeMap R n) := by
  let := e.symm.toLinearEquiv.finiteDimensional
  obtain ⟨B,ha,ho,hc⟩ := exists_contractible_coordinate_neighborhood E D.center
  have hs : range i ⊆ D.project ⁻¹' B := by
    rintro _ ⟨z,rfl⟩
    rwa [mem_preimage,D.project_curve]
  obtain ⟨U,hU,hi,hW,φ,hφ⟩ := exists_homotopyEquiv_range D.curve.holomorphic
    D.curve.embedding D.curve.immersion (ho.preimage D.continuous) hs
  exact Singular.isIso_relative_of_collapse R D.projection (fun _ ↦ D.project_eq_center)
    (D.proper.isClosedMap.isQuotientMap D.continuous D.surjective)
    D.isOpenEmbedding_off ha hc hU hi hW φ hφ n

end Contraction

end ComplexGeometry
