module

public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
public import ComplexGeometry.Divisor.LineBundle.DivisorSectionBound
import ComplexGeometry.Divisor.Multiplicity.MaximalVanishingExistence
import ComplexGeometry.Divisor.Residual.ResidualComponent
import ComplexGeometry.Divisor.Residual.ResidualDegree
import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
import ComplexGeometry.Surface.Divisor.Connected.ResidualIntersection

/-!
# Sections of nonpositive multidegree on numerically connected curves
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}

namespace LineCocycle

open CategoryTheory

namespace IsCompactDivisor

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (D : IsCompactDivisor s) (C : ↥(divisorComponents s))
  [T2Space X] (d : finrank ℂ E = 2)
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  (H : IsDivisorLine s A) {u : moduleCohomology A 0}

namespace IsNumericallyConnected

variable (h : D.IsNumericallyConnected d) (hle : ∀ j, D.multidegree d H j ≤ 0)

include h hle

/-- Every nonzero section is a generator, including at nonreduced and
singular points. -/
theorem generates (hu : u ≠ 0) (x : X) :
    IsDivisorGenerator s (cohomologyZeroGerm A x u) := by
  by_cases hx : s.val x = 0
  · obtain ⟨μ,J,t,f,ht⟩ := exists_isMaximalVanishing D.dense D.compact u
    have h₀ := nowhere_zero_of_maximal D d H h hle hu ht
    have hfx : f.val x = 0 := by
      rw [← ht.factor,Hom.mapSections_apply] at hx
      exact (mul_eq_zero.mp hx).resolve_right (h₀ x)
    let R := D.residual ht.factor
    obtain ⟨j,hj⟩ := R.exists_component hfx
    let Y := R.normalization j d
    have hby (y : Y.Source) : f.val (Y.map y) = 0 := component_zero j (Y.mem y)
    have hn := ht.residualHom_ne_zero H.frames D.dense
      (R.component j).isReduced_reducedSection j.property.1.1.nonempty
      Y.holomorphic Y.isNormalization.range_eq hby
    have hh := hle (D.residualComponent ht.factor j)
    rw [D.multidegree_eq _ d H H.frames Y.isNormalization] at hh
    obtain ⟨y,rfl⟩ := Y.isNormalization.exists_point hj
    exact ht.vanishes.generates_of_degree_nonpos H.frames ht.factor D.dense
      Y.holomorphic hby h₀ hn hh y
  · exact H.isDivisorGenerator_of_unit hx _

theorem injective_evaluate (F : DivisorFrames s A) (hx : s.val x = 0) :
    Injective (F.evaluate hx) :=
  F.injective_evaluate_of_generators hx (fun _ hu ↦ generates D d H h hle hu)

theorem finiteDimensional : FiniteDimensional ℂ (moduleCohomology A 0) := by
  obtain ⟨x,hx⟩ := h.1
  exact H.frames.finiteDimensional_of_generators hx (fun _ hu ↦ generates D d H h hle hu)

theorem finrank_le_one : finrank ℂ (moduleCohomology A 0) ≤ 1 := by
  obtain ⟨x,hx⟩ := h.1
  exact H.frames.finrank_le_one_of_generators hx (fun _ hu ↦ generates D d H h hle hu)

theorem finrank_eq_one_iff :
    finrank ℂ (moduleCohomology A 0) = 1 ↔ Nonempty (divisorStructureModule s ≅ A) := by
  obtain ⟨x,hx⟩ := h.1
  exact H.frames.finrank_eq_one_iff_of_generators hx (fun _ hu ↦ generates D d H h hle hu)

end IsNumericallyConnected

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
