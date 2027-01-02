module

public import ComplexGeometry.Topology.Homology.Singular.SingularPairing
public import TauCeti.AlgebraicTopology.Singular.ReducedRelative
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ComplexGeometry.Topology.Orientation.Product.RelativeTransport

/-!
# The integral homology sequence of a topological pair
-/

@[expose] public noncomputable section

open TauCeti Function Set Topology CategoryTheory Limits AlgebraicTopology
open scoped Topology

universe u v w

namespace ComplexGeometry.Singular

variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  {S : Set X} {T : Set Y}

abbrev RelativeIntegral (S : Set X) (n : ℕ) : Type w :=
  ((TopPair.ofSubset (X := TopCat.of X) S).singularHomology integerCoefficients.{w} n :
    ModuleCat.{w} ℤ)

abbrev toRelative (S : Set X) (n : ℕ) : IntegralHomology X n →ₗ[ℤ] RelativeIntegral S n :=
  ((TopPair.ofSubset (X := TopCat.of X) S).singularHomologyπ integerCoefficients.{w} n).hom

abbrev relativeIntegralMap (f : C(X,Y)) (h : MapsTo f S T) (n : ℕ) :
    RelativeIntegral S n →ₗ[ℤ] RelativeIntegral T n :=
  (TopPair.singularHomologyMap (subsetHom f h) integerCoefficients.{w} n).hom

theorem toRelative_map (f : C(X,Y)) (h : MapsTo f S T) (n : ℕ) (u : IntegralHomology X n) :
    toRelative T n (IntegralHomology.map f n u) =
      relativeIntegralMap f h n (toRelative S n u) := by
  have hm := TopPair.singularHomologyπ_naturality (subsetHom f h) integerCoefficients.{w} n
  unfold subsetHom at hm
  rw [TopPair.ofSubsetMap_fst] at hm
  exact ConcreteCategory.congr_hom hm u

theorem ker_toRelative (S : Set X) (n : ℕ) :
    LinearMap.ker (toRelative S n) =
      LinearMap.range (IntegralHomology.map (ContinuousMap.subtypeVal S) n) := by
  have he := ((TopPair.ofSubset (X := TopCat.of X) S).singularHomology_exact_space
    integerCoefficients.{w} n).moduleCat_range_eq_ker
  change LinearMap.range (SSet.homologyMap
    (TopCat.toSSet.map (TopPair.ofSubset (X := TopCat.of X) S).map)
    integerCoefficients.{w} n).hom = LinearMap.ker (toRelative S n) at he
  rw [TopPair.ofSubset_map] at he
  exact he.symm

theorem bijective_toRelative_singleton (x : X) (k : ℕ) :
    Bijective (toRelative {x} (k + 1)) := by
  let P := TopPair.ofSubset (X := TopCat.of X) {x}
  let : ContractibleSpace P.snd := inferInstanceAs (ContractibleSpace ({x} : Set X))
  have h := TopPair.isIso_singularHomologyπ P integerCoefficients.{w} (k := k)
    (isZero_reducedSingularHomologyFunctor_of_contractibleSpace _ P.snd _)
    (isZero_reducedSingularHomologyFunctor_of_contractibleSpace _ P.snd _)
  let q := P.singularHomologyπ integerCoefficients.{w} (k+1)
  exact ⟨(ModuleCat.mono_iff_injective q).mp inferInstance,
    (ModuleCat.epi_iff_surjective q).mp inferInstance⟩

theorem surjective_toRelative (S : Set X) (k : ℕ)
    (h : IsZero ((reducedSingularHomologyFunctor integerCoefficients.{w} k).obj (TopCat.of S))) :
    Surjective (toRelative S (k+1)) := by
  let P := TopPair.ofSubset (X := TopCat.of X) S
  apply (ModuleCat.epi_iff_surjective (P.singularHomologyπ integerCoefficients.{w} (k+1))).mp
  exact (P.singularHomology_exact_relative _ (k+1) k).epi_f
    (P.singularHomologyδ_eq_zero_of_isZero _ h)

end ComplexGeometry.Singular
