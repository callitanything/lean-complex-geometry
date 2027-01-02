module

public import ANNS.ChapterII.SingularEdgeCover
public import ComplexGeometry.Topology.Homology.Singular.SingularSimplices

/-!
# The sign of the comparison in degree one

A choice of local primitives gives both a Čech cocycle of differences
and a singular cocycle of increments. Their sum is a boundary for the
total differential used in the comparison.
-/

public section

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII
open OrderedCech OrderedCech.TopologicalComparison OrderedCech.TopologicalComparison.SingularEdge
open OrderedCech.Comparison
open ANNS.Integral.CechSimplicial ANNS.Integral.FirstQuadrant
open scoped Simplicial Classical

namespace ComplexGeometry.Singular

variable {X : TopCat.{0}} {ι : Type} {U : ι → Opens X} {G : Type} [AddCommGroup G]

theorem toSingular_eq_neg_ordinaryClass (hu : iSup U = ⊤) (z : A (GX X G) U 1)
    (hz : d (GX X G) U 1 z = 0)
    (c : SC (G := G) (SmallSingular.singular X) 1)
    (a : Terms (patches U) G 0 0)
    (h₁₀ : coboundary (patches U) G 0 0 a = embed U G 1 z)
    (h₀₁ : differential (patches U) G 0 0 a = augmentation (patches U) G 1
      (restrict (union (patches U)).ι 1 c).val) :
    toSingular hu G 1 (cl z hz) = -ordinaryClass X G 1 c := by
  apply (toTotal hu G 1).injective
  rw [map_neg, toTotal_toSingular, fromCover_cl, toTotal_class]
  change cls (patches U) G 1 (cycle z hz) =
    -cls (patches U) G 1 (unionCycle (patches U) G 1 (restrict (union (patches U)).ι 1 c))
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← map_add]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨⟨single (Terms (patches U) G) 0 0 a, ?_⟩, Subtype.ext ?_⟩
  · change _ ∈ ANNS.Integral.FirstQuadrant.diagonal (Terms (patches U) G) ((1 : ℤ) - 1)
    simpa using single_diagonal (Terms (patches U) G) 0 0 a
  · change (signedDiagram (patches U) G).d (single (Terms (patches U) G) 0 0 a) =
      axis U G 1 z + single (Terms (patches U) G) 0 1
        (augmentation (patches U) G 1 (restrict (union (patches U)).ι 1 c).val)
    rw [(signedDiagram (patches U) G).d_single]
    change single (Terms (patches U) G) 1 0 (coboundary (patches U) G 0 0 a) +
      single (Terms (patches U) G) 0 1 ((-1 : ℤ)^0 • differential (patches U) G 0 0 a) = _
    simp only [pow_zero, one_smul, h₁₀, h₀₁]
    rfl

/-- Pointwise form with no regularity requirement on the vertex functions. -/
theorem toSingular_eq_neg_of_values (hu : iSup U = ⊤) (z : A (GX X G) U 1)
    (hz : d (GX X G) U 1 z = 0)
    (c : SC (G := G) (SmallSingular.singular X) 1)
    (a : ι → X → G)
    (h₁₀ : ∀ (t : Fin 2 → ι) (x : meet U t),
      a (t 1) x - a (t 0) x = (z t).val x)
    (h₀₁ : ∀ (i : ι) (s : (singularSet X) _⦋1⦌), (∀ y, s.down.hom y ∈ U i) →
      a i (edgeEquiv X s 1) - a i (edgeEquiv X s 0) = c.val s) :
    toSingular hu G 1 (cl z hz) = -ordinaryClass X G 1 c := by
  let aa : Terms (patches U) G 0 0 := fun t s ↦ a (t 0) (vertexEquiv X s.val)
  apply toSingular_eq_neg_ordinaryClass hu z hz c aa
  · funext t s
    rw [Integral.CechSimplicial.coboundary_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, Integral.SimplicialCochains.pullback]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul]
    change a (t 1) (vertexEquiv X s.val) + -a (t 0) (vertexEquiv X s.val) = (z t).val (point t s)
    rw [← sub_eq_add_neg]
    have hx : vertexEquiv X s.val = (point t s).val := by
      change s.val.down.hom _ = s.val.down.hom _
      congr 1
    rw [hx]
    exact h₁₀ t (point t s)
  · funext t s
    rw [Integral.CechSimplicial.differential_apply, Integral.SimplicialCochains.differential_apply]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul]
    change a (t 0) (vertexEquiv X ((singularSet X).δ 0 s.val)) +
      -a (t 0) (vertexEquiv X ((singularSet X).δ 1 s.val)) = c.val s.val
    rw [← sub_eq_add_neg, vertexEquiv_face_zero, vertexEquiv_face_one]
    exact h₀₁ (t 0) s.val (fun y ↦ ((mem_piece t s.val).mp s.property y) 0)

end ComplexGeometry.Singular
