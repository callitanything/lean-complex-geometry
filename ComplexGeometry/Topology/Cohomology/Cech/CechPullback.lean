module

import ComplexGeometry.Topology.Cohomology.Cech.CechDegreeOne
public import ANNS.ChapterII.SingularEdgeNatural
public import ComplexGeometry.Topology.Homology.Singular.SingularSimplices

/-!
# Pulling ordered cocycles back to a refined cover

Use the comparison on ordinary cohomology without a good cover or
separation hypotheses. In degree one it suffices to give pointwise
primitives in patches on the source.
-/

public section

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII
open OrderedCech OrderedCech.TopologicalComparison OrderedCech.TopologicalComparison.SingularEdge
open OrderedCech.Comparison
open ANNS.Integral.CechSimplicial ANNS.Integral.FirstQuadrant
open scoped Simplicial Classical

namespace ComplexGeometry.Singular

variable {X Y : TopCat.{0}} {ι κ : Type} {U : ι → Opens Y} {V : κ → Opens X}
  {G : Type} [AddCommGroup G] {g : X ⟶ Y} (r : Over g U V)
  (hu : iSup U = ⊤) (hv : iSup V = ⊤)

theorem ordinaryPull_toSingular_cl {n : ℕ} (z : A (GX Y G) U n)
    (hz : d (GX Y G) U n z = 0) :
    ordinaryPull g G n (toSingular hu G n (cl z hz)) =
      toSingular hv G n (cl (r.sections G n z) (by rw [r.sections_d, hz, map_zero])) := by
  exact (r.onCover_natural hu hv (cl z hz)).symm.trans
    (congrArg (toSingular hv G n) (r.onCover_cl hu z hz))

include hv in
theorem ordinaryPull_toSingular_eq_neg_of_values (z : A (GX Y G) U 1)
    (hz : d (GX Y G) U 1 z = 0)
    (c : SC (G := G) (SmallSingular.singular X) 1) (a : κ → X → G)
    (h₁₀ : ∀ (t : Fin 2 → κ) (x : meet V t),
      a (t 1) x - a (t 0) x = (z (r.index ∘ t)).val (r.meetMap t x))
    (h₀₁ : ∀ (i : κ) (s : (singularSet X) _⦋1⦌), (∀ y, s.down.hom y ∈ V i) →
      a i (edgeEquiv X s 1) - a i (edgeEquiv X s 0) = c.val s) :
    ordinaryPull g G 1 (toSingular hu G 1 (cl z hz)) = -ordinaryClass X G 1 c := by
  apply (ordinaryPull_toSingular_cl r hu hv z hz).trans
  exact toSingular_eq_neg_of_values hv (r.sections G 1 z) _ c a h₁₀ h₀₁

end ComplexGeometry.Singular
