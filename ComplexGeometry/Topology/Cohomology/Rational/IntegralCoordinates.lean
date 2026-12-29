module

public import ComplexGeometry.Algebra.LinearMap.IntegralBasis
public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback
public import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Integral matrices for arbitrary continuous self maps on rational cohomology
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry

open Module RationalCohomology

variable (X : Type) [TopologicalSpace X] (n : ℕ)

theorem RationalHomology.integral_span_eq_top :
    Submodule.span ℚ ((LinearMap.range (IntegralHomology.toRational X n)) :
      Set (RationalHomology X n)) = ⊤ := by
  let L := LinearMap.range (IntegralHomology.toRational X n)
  let W := Submodule.span ℚ (L : Set (RationalHomology X n))
  have hz : W.mkQ = 0 := by
    apply RationalHomology.ext_on_integral
    intro z
    exact Submodule.Quotient.mk_eq_zero W |>.mpr (Submodule.subset_span ⟨z,rfl⟩)
  exact top_unique fun x _ ↦ (Submodule.Quotient.mk_eq_zero W).mp (LinearMap.congr_fun hz x)

/-- The same basis works for every self map. The integral homology
group need only be finitely generated and may contain torsion. -/
theorem RationalCohomology.exists_basis_integral_pullback
    [Module.Finite ℤ (IntegralHomology X n)] :
    ∃ (I : Type) (_ : Fintype I) (x : Basis I ℚ (RationalCohomology X n)),
      ∀ f : C(X,X), ∀ i j, ∃ a : ℤ, x.repr (pullback f n (x j)) i = (a : ℚ) := by
  let L := LinearMap.range (IntegralHomology.toRational X n)
  let : Module.Finite ℤ L := Module.Finite.range _
  obtain ⟨I,hI,b,hb,hZ⟩ := exists_basis_of_integral_span L
    (RationalHomology.integral_span_eq_top X n)
  classical
  let x := b.dualBasis.map (periods X n).symm
  refine ⟨I,hI,x,?_⟩
  intro f i j
  have hm : RationalHomology.map f n (b i) ∈ L := by
    obtain ⟨z,hz⟩ := hb i
    exact ⟨IntegralHomology.map f n z, (IntegralHomology.toRational_map n f z).trans
      (congrArg (RationalHomology.map f n) hz)⟩
  obtain ⟨a,ha⟩ := hZ _ hm j
  refine ⟨a,?_⟩
  change b.dualBasis.repr (periods X n (pullback f n (x j))) i = _
  rw [Basis.dualBasis_repr, periods_pullback, LinearMap.comp_apply]
  change periods X n ((periods X n).symm (b.dualBasis j)) _ = _
  rw [LinearEquiv.apply_symm_apply, Basis.dualBasis_apply, ha]

end ComplexGeometry
