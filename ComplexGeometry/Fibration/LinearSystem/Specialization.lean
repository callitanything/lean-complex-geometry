module

import ComplexGeometry.Fibration.LinearSystem.FiberCoefficients
public import ComplexGeometry.Fibration.LinearSystem.Relation
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Divisor.Weight.WeightedDivisibility
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Specializing a relation at a zero of its last coefficient
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [PreconnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T1Space B] [ConnectedSpace B] [Nontrivial B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  {ι κ ν I : Type*} [Fintype I] {L : LineCocycle E X ι} {A : LineCocycle ℂ B κ}
  {s : I → L.sections} (hi : LinearIndependent ℂ s)
  {H : LineCocycle ℂ B ν} {t : ((H.pullback hp).tensor L).sections}
  {w : I → (A.tensor H).sections} {a : A.sections}
  (h : ∀ b, ∀ u : L.sections, DividesSection (fiberDivisorSection hp b) u → u = 0)

include hs hi h in
omit [T1Space B] in
theorem coefficients_zero_of_relation (he : relationMap hp A s t (w,a) = 0)
    {b : B} (hb : a.val b = 0) : ∀ i, (w i).val b = 0 := by
  apply coefficients_zero_of_fiber hp hs hi b (h b)
  have hd : DividesSection (fiberDivisorSection hp b) (A.pullbackSections hp a) :=
    (((isPointSection b).dividesSection_iff a).mpr hb).pullback hp
  have ht := hd.trans (dividesSection_tensorSections _ t)
  apply ht.trans
  refine ⟨(pullbackTwistAssoc hp A H L).symm.hom,?_⟩
  exact (sub_eq_zero.mp he).symm

include hs hi h in
omit [T1Space B] in
theorem last_coefficient_ne_zero (he : relationMap hp A s t (w,a) = 0)
    (hn : (w,a) ≠ 0) : a ≠ 0 := by
  intro ha
  apply hn
  refine Prod.ext ?_ ha
  funext i
  apply Subtype.ext
  funext b
  exact coefficients_zero_of_relation hp hs hi h he
    (show a.val b = 0 by rw [ha]; rfl) i

end ComplexGeometry.LineCocycle
