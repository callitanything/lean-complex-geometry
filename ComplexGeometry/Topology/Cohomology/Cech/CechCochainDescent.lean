module

public import ANNS.ChapterII.SingularEdgeCover
public import ComplexGeometry.Topology.Homology.Singular.SingularSimplices

/-!
# Degree two descent for ordinary and ordered Čech cochains

For open covers without acyclicity hypotheses, compare an ordered Čech
cocycle with a singular cocycle by two cochains of total degree one. In
Čech degree one the signed vertical differential carries a minus sign.
-/

public section

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII
open OrderedCech OrderedCech.TopologicalComparison OrderedCech.TopologicalComparison.SingularEdge
open OrderedCech.Comparison
open ANNS.Integral.CechSimplicial ANNS.Integral.FirstQuadrant
open scoped Simplicial Classical

namespace ComplexGeometry.Singular

variable {X : TopCat.{0}} {ι : Type} {U : ι → Opens X} {G : Type} [AddCommGroup G]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem toSingular_eq_ordinaryClass (hu : iSup U = ⊤) (z : A (GX X G) U 2)
    (hz : d (GX X G) U 2 z = 0)
    (c : SC (G := G) (SmallSingular.singular X) 2)
    (a : Terms (patches U) G 0 1) (b : Terms (patches U) G 1 0)
    (h₂₀ : coboundary (patches U) G 0 1 b = embed U G 2 z)
    (h₁₁ : coboundary (patches U) G 1 0 a = differential (patches U) G 0 1 b)
    (h₀₂ : differential (patches U) G 1 0 a = -augmentation (patches U) G 2
      (restrict (union (patches U)).ι 2 c).val) :
    toSingular hu G 2 (cl z hz) = ordinaryClass X G 2 c := by
  apply (toTotal hu G 2).injective
  rw [toTotal_toSingular, fromCover_cl, toTotal_class]
  change cls (patches U) G 2 (cycle z hz) =
    cls (patches U) G 2 (unionCycle (patches U) G 2 (restrict (union (patches U)).ι 2 c))
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨⟨single (Terms (patches U) G) 0 1 a + single (Terms (patches U) G) 1 0 b, ?_⟩,
    Subtype.ext ?_⟩
  · change _ ∈ ANNS.Integral.FirstQuadrant.diagonal (Terms (patches U) G) ((2 : ℤ) - 1)
    apply add_mem
    · simpa using single_diagonal (Terms (patches U) G) 0 1 a
    · simpa using single_diagonal (Terms (patches U) G) 1 0 b
  · change (signedDiagram (patches U) G).d
      (single (Terms (patches U) G) 0 1 a + single (Terms (patches U) G) 1 0 b) =
        axis U G 2 z - single (Terms (patches U) G) 0 2
          (augmentation (patches U) G 2 (restrict (union (patches U)).ι 2 c).val)
    rw [map_add, (signedDiagram (patches U) G).d_single,
      (signedDiagram (patches U) G).d_single]
    change single (Terms (patches U) G) 1 1 (coboundary (patches U) G 1 0 a) +
      single (Terms (patches U) G) 0 2 ((-1 : ℤ)^0 • differential (patches U) G 1 0 a) +
      (single (Terms (patches U) G) 2 0 (coboundary (patches U) G 0 1 b) +
      single (Terms (patches U) G) 1 1 ((-1 : ℤ)^1 • differential (patches U) G 0 1 b)) = _
    simp only [pow_zero, pow_one, one_smul, neg_one_smul, h₂₀, h₁₁, h₀₂, single_neg]
    change _ = single (Terms (patches U) G) 2 0 (embed U G 2 z) - _
    abel

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The same comparison on points, edges and triangles. The functions on
vertices and edges may have arbitrary values outside their patches. -/
theorem toSingular_eq_of_values (hu : iSup U = ⊤) (z : A (GX X G) U 2)
    (hz : d (GX X G) U 2 z = 0)
    (c : SC (G := G) (SmallSingular.singular X) 2)
    (a : ι → (singularSet X) _⦋1⦌ → G) (b : ι → ι → X → G)
    (h₂₀ : ∀ (t : Fin 3 → ι) (x : meet U t),
      b (t 1) (t 2) x - b (t 0) (t 2) x + b (t 0) (t 1) x = (z t).val x)
    (h₁₁ : ∀ (i j : ι) (s : (singularSet X) _⦋1⦌), (∀ y, s.down.hom y ∈ U i) →
      (∀ y, s.down.hom y ∈ U j) → a j s - a i s =
        b i j (edgeEquiv X s 1) - b i j (edgeEquiv X s 0))
    (h₀₂ : ∀ (i : ι) (s : (singularSet X) _⦋2⦌), (∀ y, s.down.hom y ∈ U i) →
      Integral.SimplicialCochains.differential (singularSet X) G 1 (a i) s = -c.val s) :
    toSingular hu G 2 (cl z hz) = ordinaryClass X G 2 c := by
  let aa : Terms (patches U) G 0 1 := fun t s ↦ a (t 0) s.val
  let bb : Terms (patches U) G 1 0 := fun t s ↦ b (t 0) (t 1) (vertexEquiv X s.val)
  apply toSingular_eq_ordinaryClass hu z hz c aa bb
  · funext t s
    rw [Integral.CechSimplicial.coboundary_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, Integral.SimplicialCochains.pullback]
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul,
      neg_one_smul, neg_sq, one_pow]
    change b (t 1) (t 2) (vertexEquiv X s.val) + -b (t 0) (t 2) (vertexEquiv X s.val) +
      b (t 0) (t 1) (vertexEquiv X s.val) = (z t).val (point t s)
    rw [← sub_eq_add_neg]
    have hx : vertexEquiv X s.val = (point t s).val := by
      change s.val.down.hom _ = s.val.down.hom _
      congr 1
    rw [hx]
    exact h₂₀ t (point t s)
  · funext t s
    rw [Integral.CechSimplicial.coboundary_apply, Integral.CechSimplicial.differential_apply,
      Integral.SimplicialCochains.differential_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, Integral.SimplicialCochains.pullback]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul]
    change a (t 1) s.val + -a (t 0) s.val =
      b (t 0) (t 1) (vertexEquiv X ((singularSet X).δ 0 s.val)) +
        -b (t 0) (t 1) (vertexEquiv X ((singularSet X).δ 1 s.val))
    rw [← sub_eq_add_neg, ← sub_eq_add_neg, vertexEquiv_face_zero, vertexEquiv_face_one]
    exact h₁₁ (t 0) (t 1) s.val
      (fun y ↦ ((mem_piece t s.val).mp s.property y) 0)
      (fun y ↦ ((mem_piece t s.val).mp s.property y) 1)
  · funext t s
    rw [Integral.CechSimplicial.differential_apply,
      Integral.SimplicialCochains.differential_apply]
    simp only [Pi.neg_apply]
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul,
      neg_one_smul, neg_sq, one_pow]
    have hh := h₀₂ (t 0) s.val (fun y ↦ ((mem_piece t s.val).mp s.property y) 0)
    rw [Integral.SimplicialCochains.differential_apply, Fin.sum_univ_three] at hh
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul,
      neg_one_smul, neg_sq, one_pow] at hh
    change a (t 0) ((singularSet X).δ 0 s.val) +
      -a (t 0) ((singularSet X).δ 1 s.val) + a (t 0) ((singularSet X).δ 2 s.val) = -c.val s.val
    exact hh

end ComplexGeometry.Singular
