module

public import ComplexGeometry.Topology.Homology.DegreeOne.IntegralRelative

/-!
# Integral homology maps induced by collapsing a subset

Positive homology of the quotient agrees with relative homology upstairs.
The absolute map has kernel given by the original inclusion.
-/

@[expose] public noncomputable section

open TauCeti Function Set Topology CategoryTheory Limits AlgebraicTopology
open scoped Topology

universe u v w

namespace ComplexGeometry.Singular

variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  {S : Set X} {T : Set Y}

theorem bijective_map_homeomorph (e : X ≃ₜ Y) (n : ℕ) :
    Bijective (IntegralHomology.map (⟨e,e.continuous⟩ : C(X,Y)) n) := by
  have h := e.toHomotopyEquiv.isIso_homologyMap integerCoefficients.{w} n
  exact ConcreteCategory.bijective_of_isIso
    (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom e.toHomotopyEquiv.toFun))
      integerCoefficients.{w} n)

theorem ker_toRelative_range (i : C(Y,X)) (hi : IsEmbedding i) (n : ℕ) :
    LinearMap.ker (toRelative (range i) n) = LinearMap.range (IntegralHomology.map i n) := by
  let e := hi.toHomeomorph
  let j := ContinuousMap.subtypeVal (range i)
  have hm (z : IntegralHomology Y n) :
      IntegralHomology.map j n (IntegralHomology.map (⟨e,e.continuous⟩ : C(Y,range i)) n z) =
        IntegralHomology.map i n z := (IntegralHomology.map_comp ⟨e,e.continuous⟩ j n z).symm
  rw [ker_toRelative]
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨v,rfl⟩ := (bijective_map_homeomorph e n).surjective u
    exact ⟨v,(hm v).symm⟩
  · rintro ⟨v,rfl⟩
    exact ⟨_,hm v⟩

theorem ker_integralMap_of_collapse {a : Y} (f : C(X,Y)) (h : MapsTo f S {a}) (k : ℕ)
    (hi : Injective (relativeIntegralMap f h (k+1))) :
    LinearMap.ker (IntegralHomology.map f (k+1)) = LinearMap.ker (toRelative S (k+1)) := by
  ext z
  rw [LinearMap.mem_ker,LinearMap.mem_ker,
    ← map_eq_zero_iff _ (bijective_toRelative_singleton a k).injective,
    toRelative_map f h, map_eq_zero_iff _ hi]

theorem surjective_integralMap_of_collapse {a : Y} (f : C(X,Y)) (h : MapsTo f S {a}) (k : ℕ)
    (hi : Surjective (relativeIntegralMap f h (k+1))) (hs : Surjective (toRelative S (k+1))) :
    Surjective (IntegralHomology.map f (k+1)) := by
  intro y
  obtain ⟨z,hz⟩ := hi (toRelative {a} (k+1) y)
  obtain ⟨x,rfl⟩ := hs z
  refine ⟨x,(bijective_toRelative_singleton a k).injective ?_⟩
  rw [toRelative_map f h,hz]

theorem surjective_toRelative_one (S : Set X) [PathConnectedSpace S] :
    Surjective (toRelative S 1) :=
  surjective_toRelative S 0 (isZero_reducedSingularHomologyFunctor_zero _ (TopCat.of S))

theorem surjective_toRelative_succ (S : Set X) (k : ℕ)
    [Subsingleton (IntegralHomology S (k+1))] :
    Surjective (toRelative S (k+1+1)) := by
  apply surjective_toRelative
  have h : IsZero (((singularHomologyFunctor (ModuleCat.{w} ℤ) (k+1)).obj
      integerCoefficients.{w}).obj (TopCat.of S)) := ModuleCat.isZero_iff_subsingleton.mpr
    (inferInstanceAs (Subsingleton (IntegralHomology S (k+1))))
  exact h.of_iso ((reducedSingularHomologySuccIso _ k).app _)

end ComplexGeometry.Singular
