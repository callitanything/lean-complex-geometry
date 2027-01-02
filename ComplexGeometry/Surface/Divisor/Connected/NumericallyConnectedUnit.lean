module

import ComplexGeometry.Surface.Divisor.Connected.ConnectedDivisorSections
public import ComplexGeometry.Curve.Divisor.Section.DivisorUnit
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness

/-!
# All functions on a numerically connected curve are constant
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

theorem multidegree_structure :
    D.multidegree d (isDivisorLine_divisorModule (trivial E X) s) = 0 := by
  funext j
  rw [D.multidegree_divisorModule,degreeOnCurve]
  exact (isTrivial_trivial ℂ (D.normalization j d).Source).degree_eq_zero

theorem multidegree_eq_zero_of_iso (e : divisorStructureModule s ≅ A) :
    D.multidegree d H = 0 :=
  ((D.multidegree_iso d (isDivisorLine_divisorModule (trivial E X) s) H e).symm).trans
    (D.multidegree_structure d)

namespace IsNumericallyConnected

variable (h : D.IsNumericallyConnected d)

include h

theorem finrank_structure :
    finrank ℂ (moduleCohomology (divisorStructureModule s) 0) = 1 := by
  apply (finrank_eq_one_iff D d (isDivisorLine_divisorModule (trivial E X) s) h ?_).mpr
  · exact ⟨CategoryTheory.Iso.refl _⟩
  intro j
  rw [D.multidegree_structure]
  exact le_rfl

/-- No nilpotent global functions survive. -/
theorem existsUnique_constant (v : moduleCohomology (divisorStructureModule s) 0) :
    ∃! c : ℂ, c • divisorOne s = v := by
  obtain ⟨y,hy⟩ := h.1
  let G := isDivisorLine_divisorModule (trivial E X) s
  let ev := G.frames.evaluate hy
  have hi : Injective ev := injective_evaluate D d G h (by
    intro j
    unfold G
    rw [D.multidegree_structure]
    exact le_rfl) G.frames hy
  have hn : ev (divisorOne s) ≠ 0 :=
    (G.frames.evaluate_ne_zero_iff hy _).mpr (isDivisorGenerator_unit s y)
  refine ⟨ev v / ev (divisorOne s),hi ?_,?_⟩
  · rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn]
  intro c hc
  apply (eq_div_iff hn).mpr
  rw [← smul_eq_mul,← map_smul,hc]

end IsNumericallyConnected

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
