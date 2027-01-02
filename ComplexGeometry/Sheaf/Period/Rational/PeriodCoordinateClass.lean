module

import ComplexGeometry.Sheaf.Period.Rational.FullPeriods
public import ComplexGeometry.Sheaf.Period.Rational.LatticeClass
public import ComplexGeometry.Algebra.Lattice.Complex.PeriodBasis
public import ComplexGeometry.Topology.Betti.Basic

/-!
# Vanishing and separation of the components of a period class
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open Module

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
  {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]

/-- Apply one complex coordinate to a system of columns. -/
def columnCoordinate (b : Basis ι ℝ (J → ℂ)) (j : J) : (ι → ℤ) →+ ℂ where
  toFun u := periodColumns b u j
  map_zero' := by simp
  map_add' u v := by simp

omit [Fintype J] in
theorem vanishing_columnCoordinate (b : Basis ι ℝ (J → ℂ))
    (x : ι → Hs (GX (TopCat.of X) ℤ) 1) (j : J)
    (h : (∑ i, b i j • integralHolomorphicClass E X 1 (x i)) = 0) :
    constantHolomorphicClass E X (columnCoordinate b j) 1 (integralTupleClass x) = 0 := by
  rw [constantHolomorphicClass_tuple]
  simpa only [columnCoordinate, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    periodColumns_single] using h

omit [Fintype J] in
theorem realFunctional_eq_zero_of_period_class (b : Basis ι ℝ (J → ℂ))
    {x : ι → Hs (GX (TopCat.of X) ℤ) 1}
    (hx : LinearIndependent ℝ (fun i ↦ integralHolomorphicClass E X 1 (x i)))
    (f : (J → ℂ) →ₗ[ℝ] ℝ)
    (hf : constantHolomorphicClass E X
      (Complex.ofRealHom.toAddMonoidHom.comp
        (f.toAddMonoidHom.comp (periodColumns b).toAddMonoidHom)) 1 (integralTupleClass x) = 0) :
    f = 0 := by
  rw [constantHolomorphicClass_tuple] at hf
  have he : (∑ i, f (b i) • integralHolomorphicClass E X 1 (x i)) = 0 := by
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, periodColumns_single] at hf
    exact hf
  exact b.ext fun i ↦ Fintype.linearIndependent_iff.mp hx (fun j ↦ f (b j)) he i

/-- The complex coordinates kill this class. No nonzero real linear
functional kills it after inclusion of the values in the complex numbers. -/
theorem exists_full_period_class [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
    [CompactSpace X] [PreconnectedSpace X] [T2Space X] {q : ℕ}
    (hq : finrank ℂ (holomorphicCohomology E X 1) = q)
    (hb : ((2 * q : ℕ) : ℕ∞) ≤ firstBettiNumber X) :
    ∃ (b : Basis (Fin (2 * q)) ℝ (Fin q → ℂ))
        (u : Hs (GX (TopCat.of X) (Fin (2 * q) → ℤ)) 1),
        (∀ j, constantHolomorphicClass E X (columnCoordinate b j) 1 u = 0) ∧
        ∀ f : (Fin q → ℂ) →ₗ[ℝ] ℝ,
          constantHolomorphicClass E X
            (Complex.ofRealHom.toAddMonoidHom.comp
              (f.toAddMonoidHom.comp (periodColumns b).toAddMonoidHom)) 1 u = 0 → f = 0 := by
  obtain ⟨x,b,hx,hr⟩ := exists_full_period_basis E hq hb
  exact ⟨b,integralTupleClass x,fun j ↦ vanishing_columnCoordinate b x j (hr j),
    realFunctional_eq_zero_of_period_class b hx⟩

end ComplexGeometry
