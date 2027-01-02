module

import ComplexGeometry.Surface.Blowup.Pencil.PencilIndexSum
import ComplexGeometry.Surface.Fibration.VerticalField.SphereField
import ComplexGeometry.Surface.Blowup.Pencil.PencilCanonical
import ComplexGeometry.Surface.Blowup.Pencil.IntegralFibers
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Section.Jacobian.Section
public import ComplexGeometry.Surface.Blowup.Pencil.Resolution
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import TauCeti.Geometry.Manifold.Morse.CWModel

/-!
# Sum the indices on the resolved anticanonical pencil
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup.PencilResolution

open Module LineCocycle TauCeti

open scoped TauCeti.ComplexManifold
open Singular

open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  {e : E ≃L[ℂ] ℂ × ℂ} {a : M}
variable (D : PencilResolution e a s t)
variable {u : (H.power 2).sections} {v : (H.power 3).sections}
variable (hu : H.intersectionNumber (finrank_eq_two e) H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber (finrank_eq_two e) C.reducedLine)
    (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s)
    (ha : commonZeros s t = {a}) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) (i : (H.weightedJacobianLine 2).Iso (H.power 3))
    (he : v = i.sectionsEquiv (weightedJacobian k s t u))

include D hu hp hs hn ha hv he in
theorem eulerChar_eq_twelve_of_ramification (hK : Nonempty ((canonicalLine E M).Iso (H.power (-1))))
    (hk : (canonicalLine E M).intersectionNumber (finrank_eq_two e) H = -1) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (PointBlowup e a)
    eulerChar (PointBlowup e a) = 12 := by
  obtain ⟨I⟩ := D.verticalCanonicalIso hK
  obtain ⟨_,b,hd,_,_⟩ := (D.elliptic hu hp hk).exists_regularFiber
  obtain ⟨V,hV,hZ,hL⟩ :=
    exists_sphere_field_with_vertical_germs D.holomorphic I.hom e.toLinearEquiv hd I.ne_zero
  exact D.eulerChar_eq_twelve_of_vertical_germs hu hp hs hn ha hv k i he
    (hyperplane.power (-1)) I.hom hk hV hZ hL

end ComplexGeometry.PointBlowup.PencilResolution
