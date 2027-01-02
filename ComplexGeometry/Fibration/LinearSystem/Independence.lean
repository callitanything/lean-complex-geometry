module

import ComplexGeometry.Fibration.LinearSystem.RemovePoint
import ComplexGeometry.Fibration.LinearSystem.ConstantRelation
import ComplexGeometry.Curve.Degree.NonpositiveDegree
public import ComplexGeometry.Fibration.LinearSystem.Relation
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Fibration.LinearSystem.Specialization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Independence over the base in an extra twist
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module CurveDivisor

universe u

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [PreconnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B] [ConnectedSpace B] [Nontrivial B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  {ι ν I : Type*} {κ : Type u} [Fintype I] {L : LineCocycle E X ι} {A : LineCocycle ℂ B κ}
  {s : I → L.sections} (hi : LinearIndependent ℂ s)
  {H : LineCocycle ℂ B ν} {t : ((H.pullback hp).tensor L).sections}
  (h : ∀ b, ∀ u : L.sections, DividesSection (fiberDivisorSection hp b) u → u = 0)
  {u : H.sections} (hu : u ≠ 0) (hH : finrank ℂ H.sections = 1)
  (ht : ∀ v : L.sections, (H.pullback hp).tensorSections L (H.pullbackSections hp u) v ≠ t)

include hs hi h hu hH ht

/-- If the original sections stay independent modulo each full fiber,
one section outside their twist by a single generator adds a new
independent direction even with varying coefficients on the base. -/
theorem injective_relationMap (A : LineCocycle ℂ B κ) : Injective (relationMap hp A s t) := by
  have aux (n : ℕ) : ∀ {κ' : Type u} (J : LineCocycle ℂ B κ'), J.degree ≤ n →
      Injective (relationMap hp J s t) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro κ' J hj
      apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨w,a⟩ he
      by_contra hn
      have ha := last_coefficient_ne_zero hp hs hi h he hn
      by_cases hz : ∀ z, a.val z ≠ 0
      · obtain ⟨v,hv⟩ := exists_tensor_of_constant_relation hp he hz hu hH
        exact ht v hv
      push Not at hz
      obtain ⟨b,hb⟩ := hz
      obtain ⟨κ'',J',w',a',hd,ha',he'⟩ := exists_smaller_relation hp hs hi h he ha hb
      have hp' := degree_nonneg_of_section ha'
      have hinj := ih J'.degree.toNat (by omega) J' (by omega)
      exact ha' (congrArg Prod.snd (hinj (he'.trans (map_zero _).symm)))
  exact aux A.degree.toNat A (by omega)

end ComplexGeometry.LineCocycle
