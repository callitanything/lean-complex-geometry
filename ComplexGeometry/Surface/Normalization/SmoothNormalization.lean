module

import ComplexGeometry.Surface.Normalization.Genus
public import ComplexGeometry.Surface.Exceptional.Basic
import ComplexGeometry.Curve.Topology.CurveBetti
public import ComplexGeometry.Curve.Normalization.Basic
public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Divisor.Multiplicity.MultiplicityOne
import ComplexGeometry.Divisor.Reduced.ReducedMultiplicity

/-!
# Smooth rational curves from the normalization genus formula
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

open Module holomorphicGerms LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {S : Set X} {i : B → X} {x : X} {b : B}

namespace IsCurveNormalization

variable (h : IsCurveNormalization E S i)

include h in
theorem closedEmbedding_of_smooth (hs : IsSmoothHypersurface ℂ E S) :
    Topology.IsClosedEmbedding i := by
  have hi : Injective i := fun a b e ↦ h.unique b (hs.slice _ (h.mem _)) a e
  exact .of_continuous_injective_isClosedMap h.holomorphic.continuous hi h.proper.isClosedMap

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space X] (d : finrank ℂ E = 2)
variable [T2Space B] [CompactSpace X] [ConnectedSpace B]
  {ι : Type*} {L : LineCocycle E X ι} {s : L.sections} (hr : L.IsReducedSection s S)

include h d hr in
theorem exists_embeddedRationalCurve_of_arithmeticGenus_eq_zero (hz : arithmeticGenus s = 0) :
    ∃ j : RiemannSphere → X, IsEmbeddedRationalCurve E j ∧ range j = S := by
  let := h.compactSpace
  obtain ⟨hg,hs⟩ := (h.arithmeticGenus_eq_zero_iff d hr).mp hz
  obtain ⟨φ⟩ := (curveGenus_eq_zero_iff_sphere B).mp hg
  refine ⟨i ∘ φ.symm,⟨h.holomorphic.comp φ.symm.contMDiff,
    (h.closedEmbedding_of_smooth hs).isEmbedding.comp φ.symm.toHomeomorph.isEmbedding,?_⟩,?_⟩
  · intro z
    rw [mfderiv_comp z ((h.holomorphic _).mdifferentiableAt (by simp))
      ((φ.symm.contMDiff _).mdifferentiableAt (by simp)),
      ← Diffeomorph.mfderivToContinuousLinearEquiv_coe (x := z) φ.symm (by simp)]
    exact (h.immersion _ (hs.slice _ (h.mem _))).comp
      (φ.symm.mfderivToContinuousLinearEquiv (by simp) z).injective
  · rw [Set.range_comp,show range φ.symm = univ from φ.symm.surjective.range_eq,image_univ,h.range_eq]

end IsCurveNormalization

variable {j : RiemannSphere → X}

theorem IsEmbeddedRationalCurve.isCurveNormalization [T2Space X]
    (hj : IsEmbeddedRationalCurve E j) : IsCurveNormalization E (range j) j where
  holomorphic := hj.holomorphic
  proper := hj.holomorphic.continuous.isProperMap
  finite _ := (Set.subsingleton_singleton.preimage hj.embedding.injective).finite
  range_eq := rfl
  unique _ _ _ h := hj.embedding.injective h
  immersion b _ := hj.immersion b

theorem LineCocycle.IsReducedSection.isDefiningSection [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) ∞ X] {ι : Type*} {L : LineCocycle E X ι} {s : L.sections}
    (hr : L.IsReducedSection s S) (d : finrank ℂ E = 2)
    (hs : IsSmoothHypersurface ℂ E S) : IsDefiningSection s S := by
  refine ⟨hr.eq_zero_iff,?_⟩
  intro y hy
  let e : E ≃ₗ[ℂ] ℂ × ℂ := LinearEquiv.ofFinrankEq _ _ (by simp [finrank_prod,d])
  have hx := (hr.eq_zero_iff _).mp hy
  exact (multiplicityAt_eq_one_iff e hy).mp
    (hr.multiplicityAt_eq_one_iff_mem.mpr ((hs.slice y hx).mem_hypersurfaceRegularLocus e hx))

end ComplexGeometry
