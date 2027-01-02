module

import ComplexGeometry.Manifold.Product.InclusionDifferential
import ComplexGeometry.Fibration.RegularFiber.RegularFiberDivisor
import ComplexGeometry.Divisor.Hypersurface.Cohomology
public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Product.ComplexProductModel

/-!
# The Cartier divisor of a product slice
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

attribute [local instance] productCharts isManifold_product

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]

omit [T2Space B] in
theorem isDefiningSection_product_slice (b : B) :
    IsDefiningSection (fiberDivisorSection (contMDiff_product_snd
      (F := E) (X := X)) b) (range (fun x : X ↦ (x,b))) := by
  have he : range (fun x : X ↦ (x,b)) = (Prod.snd : X × B → B) ⁻¹' {b} := by
    ext x
    exact ⟨by rintro ⟨x,rfl⟩; rfl, fun h ↦ ⟨x.1, Prod.ext rfl (Eq.symm h)⟩⟩
  rw [he]
  exact isDefiningSection_fiberDivisorSection _ b (fun x _ ↦ surjective_mfderiv_product_snd x)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]

theorem moduleEulerChar_product_slice {ι : Type*} (K : LineCocycle (E × ℂ) (X × B) ι) (b : B) :
    moduleEulerChar (divisorModule (fiberDivisorSection contMDiff_product_snd b) K) =
      (K.pullback (contMDiff_product_incl b)).holomorphicEulerChar := by
  have he : Topology.IsClosedEmbedding (fun x : X ↦ (x,b)) :=
    (contMDiff_product_incl (F := E) (X := X) (D := ℂ) b).continuous.isClosedEmbedding
      (fun _ _ h ↦ congrArg Prod.fst h)
  exact (isDefiningSection_product_slice (E := E) (X := X) b).moduleEulerChar_divisorModule_eq
    K (contMDiff_product_incl b) he (injective_mfderiv_product_incl b)

end ComplexGeometry
