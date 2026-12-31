module

public import ComplexGeometry.Topology.Cohomology.Real.IntegralValues
public import ComplexGeometry.Topology.Homology.Singular.RealNaturality

/-!
# Integral chains with real coefficients

The map to real chains is additive, commutes with the boundary and is natural.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology HomologicalComplex MonoidalCategory
open ANNS.AlgebraicTopology

namespace ComplexGeometry

open Singular

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

theorem realChain_add (x y : (chains X).X n) :
    realChain X n (x + y) = realChain X n x + realChain X n y :=
  map_add (((TopCat.of X).restrictScalarsChainMap (Int.castRingHom ℝ) realUnit).f n).hom x y

theorem realChain_neg (x : (chains X).X n) : realChain X n (-x) = -realChain X n x :=
  map_neg (((TopCat.of X).restrictScalarsChainMap (Int.castRingHom ℝ) realUnit).f n).hom x

theorem realChain_d (m : ℕ) (x : (chains X).X n) :
    realChain X m ((chains X).d n m x) = (realChains X).d n m (realChain X n x) :=
  (ConcreteCategory.congr_hom
    (((TopCat.of X).restrictScalarsChainMap (Int.castRingHom ℝ) realUnit).comm n m) x).symm

theorem realChain_map (f : TopCat.of X ⟶ TopCat.of Y) (x : (chains X).X n) :
    realChain Y n ((SSet.chainComplexMap (TopCat.toSSet.map f) integerCoefficients.{0}).f n x) =
      (SSet.chainComplexMap (TopCat.toSSet.map f) (𝟙_ (ModuleCat.{0} ℝ))).f n
        (realChain X n x) :=
  ConcreteCategory.congr_hom
    (congrArg (fun g ↦ g.f n) (restrictScalarsChainMap_natural f)) x

end ComplexGeometry
