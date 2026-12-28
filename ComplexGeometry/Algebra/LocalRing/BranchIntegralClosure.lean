module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Integral closure of a subalgebra of a finite power of a normal domain
-/

public section

open Function Set
open scoped nonZeroDivisors

namespace ComplexGeometry

namespace FiniteBranches

variable {R ι : Type*} [CommRing R] [IsDomain R] [Finite ι]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

omit [IsDomain R] in
theorem isIntegralClosure [IsIntegrallyClosed R] (A : Subalgebra R (ι → R)) :
    IsIntegralClosure (ι → R) A (ι → K) := by
  classical
  let : Algebra.IsIntegral R (ι → R) := Algebra.IsIntegral.of_finite R (ι → R)
  let : Algebra.IsIntegral R A := Algebra.IsIntegral.of_injective A.val Subtype.val_injective
  refine ⟨?_, ?_⟩
  · intro x y h
    funext i
    apply IsFractionRing.injective R K
    exact congrFun h i
  · intro x
    constructor
    · intro hx
      have hxR : IsIntegral R x := isIntegral_trans x hx
      have hcoord (i : ι) : IsIntegral R (x i) := hxR.map (Pi.evalAlgHom R (fun _ : ι ↦ K) i)
      choose y hy using fun i ↦ IsIntegrallyClosed.algebraMap_eq_of_integral (hcoord i)
      refine ⟨y, ?_⟩
      funext i
      exact hy i
    · rintro ⟨y, rfl⟩
      have hyR : IsIntegral R y := Algebra.IsIntegral.isIntegral y
      have hmap : IsIntegral R (algebraMap (ι → R) (ι → K) y) :=
        hyR.map ((Algebra.ofId (ι → R) (ι → K)).restrictScalars R)
      exact hmap.tower_top

end FiniteBranches

end ComplexGeometry
