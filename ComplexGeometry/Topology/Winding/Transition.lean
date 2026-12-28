module

public import ComplexGeometry.Topology.Cohomology.Cech.CechDegreeOne
public import ComplexGeometry.Topology.Cohomology.Cech.CechPullback
public import ComplexGeometry.Topology.Cohomology.Evaluation.ChainEvaluation
public import ComplexGeometry.Topology.Winding.Period
public import ComplexGeometry.Topology.Homology.Singular.SingularPairing
public import ANNS.ChapterII.SingularEdgeNatural

/-!
# Local logarithms and integral periods

A pullback of the integral Čech cocycle can be computed on any space
where it is a difference of local logarithms of one function. The
chosen comparison sends the differences to minus the winding cocycle.
-/

public section

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII
open OrderedCech OrderedCech.TopologicalComparison OrderedCech.TopologicalComparison.SingularEdge
open OrderedCech.Comparison
open ANNS.Integral.CechSimplicial ANNS.Integral.FirstQuadrant
open scoped Simplicial Classical

namespace ComplexGeometry.Singular.Winding

open ANNS.AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {ι : Type} {U : ι → Opens Y}
  (hu : iSup U = ⊤) (z : A (GX (TopCat.of Y) ℤ) U 1)
  (hz : d (GX (TopCat.of Y) ℤ) U 1 z = 0)
  (g : C(X, Y)) (f : C(X, ℂ)) (hf : ∀ x, f x ≠ 0)
  (l : ι → X → ℂ)
  (hc : ∀ i, ContinuousOn (l i) (g ⁻¹' (U i : Set Y)))
  (he : ∀ i x, g x ∈ U i → (LineClass.Exp (l i x)).val = f x)
  (hd : ∀ (t : Fin 2 → ι) (x : X) (hx : g x ∈ meet (X := TopCat.of Y) U t),
    l (t 1) x - l (t 0) x = ((z t).val ⟨g x, hx⟩ : ℂ))

include hc he hd

theorem singularPullback_of_logarithms :
    singularPullback ℤ g 1
      (toSingular (X := TopCat.of Y) (U := U) hu ℤ 1 (cl z hz)) =
        -ordinaryClass (TopCat.of X) ℤ 1 (cocycle f hf) := by
  let r := baseChange (TopCat.ofHom g) U
  change ordinaryPull (TopCat.ofHom g) ℤ 1 (toSingular hu ℤ 1 (cl z hz)) = _
  refine ordinaryPull_toSingular_eq_neg_of_values r hu (preimage_cover (TopCat.ofHom g) hu) z hz (cocycle f hf)
    (fun i x ↦ sheet (f x) (l i x)) ?_ ?_
  · intro t x
    apply (Int.cast_injective : Function.Injective (fun n : ℤ ↦ (n : ℂ)))
    rw [Int.cast_sub, cast_sheet (he (t 1) x (x.property 1)),
      cast_sheet (he (t 0) x (x.property 0))]
    have h := hd t x (fun j ↦ x.property j)
    change l (t 1) x - l (t 0) x = ((z (r.index ∘ t)).val (r.meetMap t x) : ℂ) at h
    linear_combination h
  · intro i s hs
    symm
    exact cochain_eq f (hc i) (fun x hx ↦ he i x hx) hs

theorem evalSingular_of_logarithms (u : FirstHomology X) :
    evalSingular Y ℤ 1 (toSingular (X := TopCat.of Y) (U := U) hu ℤ 1 (cl z hz))
        (FirstHomology.map g u) = -periods f hf u := by
  rw [← IntegralHomology.map_one g u, ← evalSingular_pullback g _ u,
    singularPullback_of_logarithms hu z hz g f hf l hc he hd]
  rw [map_neg]
  change -evalSingular X ℤ 1 (ordinaryClass (TopCat.of X) ℤ 1 (cocycle f hf)) u = _
  rw [evalSingular_ordinaryClass]
  rfl

end ComplexGeometry.Singular.Winding
