module

import ComplexGeometry.Fibration.LinearSystem.Independence
import ComplexGeometry.Curve.Canonical.CurveCanonicalDegree
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# A dimension bound from independent sections and one extra direction
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module CurveDivisor

universe u

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [PreconnectedSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B] [ConnectedSpace B] [Nontrivial B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  {ι ν I : Type*} {κ : Type u} [Fintype I] {L : LineCocycle E X ι} {A : LineCocycle ℂ B κ}
  {s : I → L.sections} (hi : LinearIndependent ℂ s)
  {H : LineCocycle ℂ B ν} {t : ((H.pullback hp).tensor L).sections}
  (h : ∀ b, ∀ u : L.sections, DividesSection (fiberDivisorSection hp b) u → u = 0)
  {u : H.sections} (hu : u ≠ 0) (hH : finrank ℂ H.sections = 1)
  (ht : ∀ v : L.sections, (H.pullback hp).tensorSections L (H.pullbackSections hp u) v ≠ t)

include hs hi h hu hH ht in
theorem finrank_twisted_lower_of_independent (A : LineCocycle ℂ B κ) :
    Fintype.card I * finrank ℂ (A.tensor H).sections + finrank ℂ A.sections ≤
      finrank ℂ (((A.tensor H).pullback hp).tensor L).sections := by
  have := A.finiteDimensional_sections
  have := (A.tensor H).finiteDimensional_sections
  have := (((A.tensor H).pullback hp).tensor L).finiteDimensional_sections
  have he := LinearMap.finrank_le_finrank_of_injective (injective_relationMap hp hs hi h hu hH ht A)
  rw [finrank_prod,finrank_pi_fintype] at he
  simpa using he

include hs hi h hu ht in
theorem finrank_twisted_lower_of_genus_one (hg : curveGenus B = 1) (hh : H.degree = 1)
    (n : ℕ) (hn : 0 < n) :
    (n + 1) * Fintype.card I + n ≤
      finrank ℂ ((((H.power n).tensor H).pullback hp).tensor L).sections := by
  have hdim (A : LineCocycle ℂ B ν) (ha : 0 < A.degree) :
      (finrank ℂ A.sections : ℤ) = A.degree := by
    have h' := A.finrank_of_degree_gt (by omega)
    omega
  have hh' : finrank ℂ H.sections = 1 := by
    have := hdim H (by omega)
    omega
  have hJ : (H.power n).degree = n := by simp [hh]
  have hJ' : ((H.power n).tensor H).degree = (n : ℤ) + 1 := by rw [degree_tensor,hh,hJ]
  have hJ₀ : finrank ℂ (H.power n).sections = n := by
    have := hdim (H.power n) (by omega)
    omega
  have hJ₁ : finrank ℂ ((H.power n).tensor H).sections = n + 1 := by
    have hh₁ := ((H.power n).tensor H).finrank_of_degree_gt (by omega)
    omega
  have he := finrank_twisted_lower_of_independent hp hs hi h hu hh' ht (H.power n)
  rwa [hJ₁,hJ₀,Nat.mul_comm] at he

end ComplexGeometry.LineCocycle
