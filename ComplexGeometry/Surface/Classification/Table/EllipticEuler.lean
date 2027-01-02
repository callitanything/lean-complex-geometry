module

import ComplexGeometry.Surface.Elliptic.Vertical.VerticalEulerTest
import ComplexGeometry.Surface.Intersection.Twisted.EulerBound
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Surface.Classification.Table.Membership
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Surface.Classification.Table.EulerCharacteristic
import ComplexGeometry.Surface.Elliptic.Discriminant.EulerBound
import ComplexGeometry.Surface.Elliptic.Discriminant.EulerSmoothSupport
import ComplexGeometry.Surface.MinimalModel.Cohomology

/-!
# The topological Euler characteristic of an elliptic surface
-/

@[expose] public noncomputable section

open Module TauCeti
open scoped ContDiff Manifold

namespace ComplexGeometry

open scoped TauCeti.ComplexManifold

namespace IsEllipticFibration

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)

include f

/-- Multiple fibers are allowed in this comparison. -/
theorem eulerChar_nonneg_and_eq_zero_iff (hm : IsRelativelyMinimal E p) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    0 ≤ eulerChar X ∧ (eulerChar X = 0 ↔ structureEulerChar E X = 0) := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  have := f.nonempty
  let : ConnectedSpace X := { toNonempty := f.surjective.nonempty }
  obtain ⟨ι,L,V,hv,hfin,ht,he⟩ := f.exists_vertical_euler_test hm
  obtain ⟨hle,heq⟩ := L.twisted_euler_bound f.dimension V hv hfin
  refine ⟨ht.trans hle,fun hz ↦ ?_,fun hχ ↦ ?_⟩
  · have ht₀ := le_antisymm (hle.trans_eq hz) ht
    exact he.mpr ⟨ht₀,heq.mp (ht₀.trans hz.symm)⟩
  · obtain ⟨ht₀,hn⟩ := he.mp hχ
    exact (heq.mpr hn).symm.trans ht₀

theorem eulerChar_pos_iff_singular_support (hm : IsRelativelyMinimal E p) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    0 < eulerChar X ↔ ∃ b, ¬ IsSmoothHypersurface ℂ E (p ⁻¹' {b}) := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  obtain ⟨hle,he⟩ := f.eulerChar_nonneg_and_eq_zero_iff hm
  have hχ := f.structureEulerChar_nonneg hm
  rw [← f.euler_pos_iff_singular_support hm]
  omega

end IsEllipticFibration

namespace MinimalModel

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X)

theorem eulerChar_of_elliptic_model (h : IsEllipticSurface E M.Space) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (M.steps : ℤ) ≤ eulerChar X ∧
      (eulerChar X = (M.steps : ℤ) ↔ structureEulerChar E X = 0) := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
  obtain ⟨B,_,_,_,_,_,_,_,p,f⟩ := h.2
  obtain ⟨hle,he⟩ := f.eulerChar_nonneg_and_eq_zero_iff (M.minimal.isRelativelyMinimal p)
  rw [← topologicalEulerChar_eq_eulerChar X, M.eulerChar_eq,
    topologicalEulerChar_eq_eulerChar M.Space, M.structureEulerChar_eq]
  omega

theorem eulerChar_of_properlyElliptic_class (h : M.HasClass .properlyElliptic) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (M.steps : ℤ) ≤ eulerChar X ∧
      (eulerChar X = (M.steps : ℤ) ↔ structureEulerChar E X = 0) := by
  have hh : IsProperlyEllipticSurface E M.Space := h
  exact M.eulerChar_of_elliptic_model hh.1

end MinimalModel

end ComplexGeometry
