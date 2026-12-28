module

public import ComplexGeometry.Topology.Homology.Singular.SingularMap
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic

/-!
# The Mayer–Vietoris boundary of a split singular cycle

For the ordered cover by U and V the boundary is represented by the
boundary of the U part. The sign is inherited from the simplicial
pushout with first map (t, -l).
-/

public section

open CategoryTheory AlgebraicTopology HomologicalComplex

universe u

namespace ComplexGeometry.Singular

variable {X : Type u} [TopologicalSpace X]

private theorem include_small {ι : Type*} (A : ι → Set X)
    {U : Set X} {i : ι} (hU : U ⊆ A i) (n : ℕ) (z : (chains U).X n) :
    (SSet.chainComplexMap ((TopCat.of X).smallSingularSubcomplex A).ι integerCoefficients.{u}).f n
      ((SSet.chainComplexMap (TopCat.toSmallSingularSubcomplex (X := TopCat.of X) A hU)
        integerCoefficients.{u}).f n z) =
      (chainMap (ContinuousMap.subtypeVal U)).f n z := by
  rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, ← Functor.map_comp,
    TopCat.toSmallSingularSubcomplex_ι]

variable {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (h : U ∪ V = Set.univ)

/-- Evaluate the topological connecting homomorphism on an integral
cycle split between the two open sets. -/
theorem mayerVietorisδ_split (m : ℕ)
    (z : (chains X).cycles (m+1)) (a : (chains U).X (m+1)) (b : (chains V).X (m+1))
    (w : (chains ↥(U ∩ V)).cycles m)
    (hs : (chainMap (ContinuousMap.subtypeVal U)).f (m+1) a +
        (chainMap (ContinuousMap.subtypeVal V)).f (m+1) b = (chains X).iCycles (m+1) z)
    (ha : (chainMap (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))).f m
      ((chains ↥(U ∩ V)).iCycles m w) = (chains U).d (m+1) m a)
    (hb : -(chainMap (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V)))).f m
      ((chains ↥(U ∩ V)).iCycles m w) = (chains V).d (m+1) m b) :
    TopCat.mayerVietorisδ (X := TopCat.of X) integerCoefficients.{u} hU hV h (m+1) m rfl
      ((chains X).homologyπ (m+1) z) = (chains ↥(U ∩ V)).homologyπ m w := by
  let S := (TopCat.of X).smallSingularSubcomplex ![U,V]
  let j := SSet.chainComplexMap S.ι integerCoefficients.{u}
  let K := S.toSSet.chainComplex integerCoefficients.{u}
  let r := TopCat.toSmallSingularSubcomplex (X := TopCat.of X)
    ![U,V] (Matrix.cons_val_zero U ![V]).superset
  let t := TopCat.toSmallSingularSubcomplex (X := TopCat.of X)
    ![U,V] ((Matrix.cons_val_one U ![V]).trans (Matrix.cons_val_zero V ![])).superset
  let z' : K.X (m+1) :=
    (SSet.chainComplexMap r integerCoefficients.{u}).f (m+1) a +
    (SSet.chainComplexMap t integerCoefficients.{u}).f (m+1) b
  have he : j.f (m+1) z' = (chains X).iCycles (m+1) z := by
    unfold z' j r t S
    rw [map_add, include_small, include_small, hs]
  have hc : K.d (m+1) m z' = 0 := by
    apply (ModuleCat.mono_iff_injective (j.f m)).mp inferInstance
    rw [← HomologicalComplex.Hom.comm_apply j, he, map_zero]
    exact (chains X).moduleCat_d_iCycles_apply _ _ _
  let c := K.moduleCatCyclesMk z' m (by simp) hc
  have hi : K.iCycles (m+1) c = z' := HomologicalComplex.iCycles_moduleCatCyclesMk ..
  have hj : cyclesMap j (m+1) c = z := by
    apply (chains X).moduleCat_iCycles_injective
    erw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, hi, he]
  have hπ : SSet.homologyMap S.ι integerCoefficients.{u} (m+1) (K.homologyπ (m+1) c) =
      (chains X).homologyπ (m+1) z := by
    rw [← hj, ← ConcreteCategory.comp_apply, homologyπ_naturality,
      ConcreteCategory.comp_apply]
  rw [← hπ, ← ConcreteCategory.comp_apply,
    TopCat.homologyMap_ι_comp_mayerVietorisδ _ hU hV h (m+1) m rfl]
  exact SSet.mayerVietorisδ_homologyπ integerCoefficients.{u} m
    (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex (X := TopCat.of X) U V)
    c a b w hi.symm ha hb

end ComplexGeometry.Singular
