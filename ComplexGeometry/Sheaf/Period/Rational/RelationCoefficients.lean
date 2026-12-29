module

public import ComplexGeometry.Sheaf.Period.Rational.LatticeClass

/-!
# Relations among integral periods and their real linear tests
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module

variable {I J : Type} [Fintype I] [DecidableEq I] {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]

/-- Evaluate an integral transition tuple against complex coefficients. -/
def periodWeights (w : I → ℂ) : (I → ℤ) →+ ℂ :=
  ((Pi.basisFun ℤ I).constr ℤ w).toAddMonoidHom

@[simp]
theorem periodWeights_single (w : I → ℂ) (i : I) :
    periodWeights w (Pi.single i 1) = w i := by
  simpa only [periodWeights, LinearMap.toAddMonoidHom_coe, Pi.basisFun_apply] using
    (Pi.basisFun ℤ I).constr_basis ℤ w i

theorem vanishing_periodWeights (x : I → Hs (GX (TopCat.of X) ℤ) 1) {w : I → ℂ}
    (h : (∑ i, w i • integralHolomorphicClass E X 1 (x i)) = 0) :
    constantHolomorphicClass E X (periodWeights w) 1 (integralTupleClass x) = 0 := by
  rw [constantHolomorphicClass_tuple]
  simpa only [periodWeights_single] using h

theorem annihilate_periodWeights (x : I → Hs (GX (TopCat.of X) ℤ) 1)
    (hx : LinearIndependent ℝ fun i ↦ integralHolomorphicClass E X 1 (x i))
    (w : J → I → ℂ) (f : (J → ℂ) →+ ℝ)
    (hf : constantHolomorphicClass E X (Complex.ofRealHom.toAddMonoidHom.comp
      (f.comp (AddMonoidHom.pi (fun j ↦ periodWeights (w j))))) 1 (integralTupleClass x) = 0) :
    ∀ i, f (fun j ↦ w j i) = 0 := by
  rw [constantHolomorphicClass_tuple] at hf
  have he (i : I) : AddMonoidHom.pi (fun j ↦ periodWeights (w j)) (Pi.single i 1) =
      fun j ↦ w j i := funext fun j ↦ periodWeights_single (w j) i
  simp only [AddMonoidHom.comp_apply, he] at hf
  exact Fintype.linearIndependent_iff.mp hx (fun i ↦ f fun j ↦ w j i) hf

end ComplexGeometry
