module

public import ComplexGeometry.Topology.Homology.Singular.SingularQuotient
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Closing a path by a family of paths from a base point
-/

@[expose] public noncomputable section

open Function unitInterval

namespace ComplexGeometry.Singular

variable {X : Type*} [TopologicalSpace X] {o x y z : X}

abbrev AbelianLoops (o : X) := Additive (Group.Abelianization (FundamentalGroup X o))

def loopClass (p : Path o o) : AbelianLoops o :=
  Additive.ofMul (Group.Abelianization.of (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk p)))

variable (P : ∀ x : X, Path o x)

def closePath (p : Path x y) : AbelianLoops o :=
  loopClass (((P x).trans p).trans (P y).symm)

def closeEdge (u : C(I, X)) : AbelianLoops o := closePath P (edgePath u)

private theorem loopClass_homotopic {p q : Path o o} (h : p.Homotopic q) :
    loopClass p = loopClass q := by
  unfold loopClass
  rw [(Path.Homotopic.Quotient.eq).mpr h]

private theorem loopClass_trans (p q : Path o o) :
    loopClass (p.trans q) = loopClass p + loopClass q := by
  unfold loopClass
  change Group.Abelianization.of (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (p.trans q))) =
    Group.Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) *
      Group.Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
  rw [mul_comm, ← map_mul, FundamentalGroup.mul_def]
  simp only [Path.Homotopic.Quotient.mk_trans]

private theorem loopClass_symm (p : Path o o) : loopClass p.symm = -loopClass p := by
  unfold loopClass
  change Group.Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p.symm)) =
    (Group.Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))⁻¹
  rw [← map_inv, FundamentalGroup.inv_def, Path.Homotopic.Quotient.mk_symm]

theorem closeEdge_path (p : Path x y) : closeEdge P p.toContinuousMap = closePath P p := by
  cases p with
  | mk u h₀ h₁ =>
    cases h₀
    cases h₁
    rfl

theorem closePath_trans (p : Path x y) (q : Path y z) :
    closePath P (p.trans q) = closePath P p + closePath P q := by
  unfold closePath
  rw [← loopClass_trans]
  apply loopClass_homotopic
  apply Path.Homotopic.Quotient.eq.mp
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (P y)).symm
    (Path.Homotopic.Quotient.mk (P y)), Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

theorem closePath_loop (p : Path o o) : closePath P p = loopClass p := by
  unfold closePath
  rw [loopClass_trans, loopClass_trans, loopClass_symm]
  abel

theorem closeEdge_face (s : C(Triangle, X)) :
    closeEdge P (face 1 s) = closeEdge P (face 2 s) + closeEdge P (face 0 s) := by
  have h := trans_homotopic_diagonal s
  have heq : closePath P ((first s).trans (second s)) = closePath P (diagonal s) := by
    apply loopClass_homotopic
    exact (Path.Homotopic.hcomp (Path.Homotopic.hcomp (Path.Homotopic.refl _) h)
      (Path.Homotopic.refl _))
  rw [closePath_trans] at heq
  have h₁ : closeEdge P (face 2 s) = closePath P (first s) := by
    simpa [first] using closeEdge_path P (first s)
  have h₂ : closeEdge P (face 0 s) = closePath P (second s) := by
    simpa [second] using closeEdge_path P (second s)
  have h₃ : closeEdge P (face 1 s) = closePath P (diagonal s) := by
    simpa [diagonal] using closeEdge_path P (diagonal s)
  rw [h₁, h₂, h₃]
  exact heq.symm

/-- The closing operation on one-chains modulo boundaries. -/
def closeChains : EdgeQuotient X →+ AbelianLoops o := liftEdge (closeEdge P) (closeEdge_face P)

end ComplexGeometry.Singular
