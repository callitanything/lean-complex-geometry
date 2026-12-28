module

public import ComplexGeometry.Topology.Homology.Singular.SingularTriangle
public import Mathlib.AlgebraicTopology.SingularSet

/-!
# Low-dimensional singular simplices

The face maps used in the edge presentation are the standard faces of
the singular simplicial set.
-/

@[expose] public noncomputable section

open CategoryTheory Simplicial Convexity unitInterval

namespace ComplexGeometry.Singular

universe u

variable (X : Type u) [TopologicalSpace X]

abbrev singularSet := TopCat.toSSet.obj (TopCat.of X)

def vertexEquiv : (singularSet X) _⦋0⦌ ≃ X :=
  (TopCat.toSSetObjEquiv (TopCat.of X) _).trans {
    toFun := fun f ↦ f (.single 0)
    invFun := fun x ↦ ContinuousMap.const _ x
    left_inv := by
      intro f
      ext x
      exact congrArg f (Subsingleton.elim (α := StdSimplex ℝ (Fin 1)) _ _)
    right_inv := fun _ ↦ rfl }

def edgeEquiv : (singularSet X) _⦋1⦌ ≃ C(I, X) :=
  (TopCat.toSSetObjEquiv (TopCat.of X) _).trans
    (StdSimplex.homeomorphI.continuousMapCongr (Homeomorph.refl _))

def triangleEquiv : (singularSet X) _⦋2⦌ ≃ C(Triangle, X) :=
  TopCat.toSSetObjEquiv (TopCat.of X) _

theorem vertexEquiv_face_zero (s : (singularSet X) _⦋1⦌) :
    vertexEquiv X ((singularSet X).δ 0 s) = edgeEquiv X s 1 := by
  change _ = TopCat.toSSetObjEquiv (TopCat.of X) _ s (StdSimplex.homeomorphI.symm 1)
  rw [StdSimplex.homeomorphI_symm_one]
  change TopCat.toSSetObjEquiv (TopCat.of X) _ s
    (StdSimplex.map (0 : Fin 2).succAbove (.single 0)) = _
  rw [StdSimplex.map_single]
  rfl

theorem vertexEquiv_face_one (s : (singularSet X) _⦋1⦌) :
    vertexEquiv X ((singularSet X).δ 1 s) = edgeEquiv X s 0 := by
  change _ = TopCat.toSSetObjEquiv (TopCat.of X) _ s (StdSimplex.homeomorphI.symm 0)
  rw [StdSimplex.homeomorphI_symm_zero]
  change TopCat.toSSetObjEquiv (TopCat.of X) _ s
    (StdSimplex.map (1 : Fin 2).succAbove (.single 0)) = _
  rw [StdSimplex.map_single]
  rfl

theorem edgeEquiv_face (s : (singularSet X) _⦋2⦌) (i : Fin 3) :
    edgeEquiv X ((singularSet X).δ i s) = face i (triangleEquiv X s) := by
  ext t
  rfl

end ComplexGeometry.Singular
