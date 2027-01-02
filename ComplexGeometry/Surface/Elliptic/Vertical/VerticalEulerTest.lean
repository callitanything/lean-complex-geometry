module

import ComplexGeometry.Surface.Elliptic.Vertical.SaturatedEquality
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Elliptic.Discriminant.EulerBound
import ComplexGeometry.Surface.Elliptic.Discriminant.EulerSmoothSupport
import ComplexGeometry.Surface.Elliptic.Vertical.SaturatedField
import ComplexGeometry.Surface.Elliptic.Vertical.VerticalPairingSign

/-!
# A numerical and pointwise criterion on a relatively minimal elliptic surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)

include f

/-- The geometric input to the Euler number comparison. The intersection
term and the isolated zeros vanish together exactly when the holomorphic
Euler characteristic vanishes. Multiple fibers are allowed. -/
theorem exists_vertical_euler_test (hm : IsRelativelyMinimal E p) :
    ∃ (ι : Type) (L : LineCocycle E X ι) (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y),
      (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      {x | V x = 0}.Finite ∧
      0 ≤ L.intersectionNumber f.dimension (L.homLine ((canonicalLine E X).power (-1 : ℤ))) ∧
      (structureEulerChar E X = 0 ↔
        L.intersectionNumber f.dimension (L.homLine ((canonicalLine E X).power (-1 : ℤ))) = 0 ∧
        ∀ x, V x ≠ 0) := by
  obtain ⟨hB,hc,hb⟩ := f.base_properties
  obtain ⟨D⟩ := f.nonempty_periodData hm
  let S := p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)}
  let : Fintype S := f.finite_criticalValues.fintype
  obtain ⟨V,hV,hfin,he⟩ := D.exists_saturated_field S rfl
  refine ⟨_,f.saturatedVerticalLine S D.R,V,hV,hfin,f.vertical_pairing_nonneg S D.R hm,
    ?_, fun h ↦ D.structureEulerChar_eq_zero_of_saturated_field hm S V he h.1 h.2⟩
  intro hz
  have hn (x : X) : (verticalExcessSection f.holomorphic f.surjective S).val x • V x ≠ 0 := by
    rw [he x]
    have ht := (f.euler_eq_zero_iff_primitiveFiber hm).mp hz (p x)
    exact (verticalField_ne_zero_iff f.holomorphic f.surjective D.R D.U D.correction
      D.e (x := x) (D.R.mem_domain (p x))).mpr (ht.transverse x ((ht.zero_iff x).mpr rfl))
  refine ⟨(f.vertical_pairing_eq_zero_iff S D.R hm).mpr ?_,?_⟩
  · intro x hx
    exact hn x (by rw [hx,zero_smul])
  · intro x hx
    exact hn x (by rw [hx,smul_zero])

end ComplexGeometry.IsEllipticFibration
