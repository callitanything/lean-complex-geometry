module

public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import ComplexGeometry.Topology.Betti.VerticalCharacter

/-!
# Functoriality and homotopy invariance on rational homology
-/

public section

open Filter Function Set
open CategoryTheory AlgebraicTopology
open scoped Topology

namespace ComplexGeometry

namespace RationalHomology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem map_comp (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) :
    (map g n).comp (map f n) = map (g.comp f) n := by
  ext z
  exact (ConcreteCategory.congr_hom
    (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).map_comp
      (TopCat.ofHom f) (TopCat.ofHom g)) z).symm

theorem map_comp_apply (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) (z : RationalHomology X n) :
    map g n (map f n z) = map (g.comp f) n z := by
  exact DFunLike.congr_fun (map_comp f g n) z

@[simp] theorem map_id (X : Type) [TopologicalSpace X] (n : ℕ) :
    map (ContinuousMap.id X) n = LinearMap.id := by
  ext z
  exact ConcreteCategory.congr_hom
    (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).map_id
      (TopCat.of X)) z

theorem map_eq_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) (n : ℕ) :
    map f n = map g n := by
  obtain ⟨H⟩ := h
  have hm := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (show TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) from H)
    (ModuleCat.of ℚ ℚ) n
  ext z
  exact ConcreteCategory.congr_hom hm z

theorem map_const_one (X : Type) [TopologicalSpace X] (y : Y) :
    map (ContinuousMap.const X y) 1 = 0 := by
  apply RationalHomology.ext_on_integral
  intro z
  simp only [LinearMap.zero_apply, ← IntegralHomology.toRational_map,
    IntegralHomology.map_one, FirstHomology.map_const, map_zero]

end RationalHomology

end ComplexGeometry
