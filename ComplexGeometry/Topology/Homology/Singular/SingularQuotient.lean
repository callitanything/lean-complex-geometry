module

public import ComplexGeometry.Topology.Homology.Singular.SingularTriangle
public import Mathlib.GroupTheory.FreeAbelianGroup

/-!
# Singular one-chains modulo triangle boundaries

We use the free abelian group on continuous maps from the unit interval.
The relations are the alternating face sums of all singular two-simplices.
The classes with zero endpoint boundary give the first homology group.
-/

@[expose] public noncomputable section

open Function Set unitInterval FreeAddCommGroup

namespace ComplexGeometry.Singular

variable {X : Type*} [TopologicalSpace X]

def triangleBoundary (s : C(Triangle, X)) : FreeAddCommGroup C(I, X) :=
  of (face 0 s) - of (face 1 s) + of (face 2 s)

def boundaries (X : Type*) [TopologicalSpace X] : AddSubgroup (FreeAddCommGroup C(I, X)) :=
  AddSubgroup.closure (range (triangleBoundary (X := X)))

abbrev EdgeQuotient (X : Type*) [TopologicalSpace X] :=
  FreeAddCommGroup C(I, X) ⧸ boundaries X

/-- Class of a singular edge, with its initial and terminal points arbitrary. -/
def edge (u : C(I, X)) : EdgeQuotient X :=
  QuotientAddGroup.mk' (boundaries X) (of u)

theorem edge_face (s : C(Triangle, X)) :
    edge (face 1 s) = edge (face 2 s) + edge (face 0 s) := by
  have hh : QuotientAddGroup.mk' (boundaries X) (triangleBoundary s) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨s, rfl⟩)
  simp only [triangleBoundary, map_add, map_sub] at hh
  unfold edge
  rw [← sub_eq_zero]
  exact (show _ = _ from by
    rw [← neg_eq_zero]
    convert hh using 1
    abel)

section Lift

variable {A : Type*} [AddCommGroup A]

/-- A function on paths which adds along the faces of every singular
triangle defines an additive map on one-chains modulo boundaries. -/
def liftEdge (f : C(I, X) → A) (h : ∀ s : C(Triangle, X),
    f (face 1 s) = f (face 2 s) + f (face 0 s)) : EdgeQuotient X →+ A :=
  QuotientAddGroup.lift (boundaries X) (lift f) (by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨s, rfl⟩
    change lift f (triangleBoundary s) = 0
    rw [triangleBoundary, map_add, map_sub, lift_apply_of, lift_apply_of, lift_apply_of, h]
    abel)

@[simp] theorem liftEdge_edge (f : C(I, X) → A)
    (h : ∀ s : C(Triangle, X), f (face 1 s) = f (face 2 s) + f (face 0 s))
    (u : C(I, X)) : liftEdge f h (edge u) = f u :=
  lift_apply_of f u

theorem edge_hom_ext {f g : EdgeQuotient X →+ A} (h : ∀ u, f (edge u) = g (edge u)) :
    f = g := by
  have he : f.comp (QuotientAddGroup.mk' (boundaries X)) =
      g.comp (QuotientAddGroup.mk' (boundaries X)) :=
    lift_ext _ _ h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact DFunLike.congr_fun he v

end Lift

/-- The endpoint boundary descends through the triangle relations. -/
def boundary (X : Type*) [TopologicalSpace X] : EdgeQuotient X →+ FreeAddCommGroup X :=
  liftEdge (fun u ↦ of (u 1) - of (u 0)) (by
    intro s
    simp only [face_zero, face_one]
    change of (s (.single 2)) - of (s (.single 0)) =
      (of (s (.single 1)) - of (s (.single 0))) + (of (s (.single 2)) - of (s (.single 1)))
    abel)

@[simp] theorem boundary_edge (u : C(I, X)) :
    boundary X (edge u) = of (u 1) - of (u 0) := by
  simp [boundary]

/-- The kernel of the endpoint boundary on the quotient. -/
abbrev Cycles (X : Type*) [TopologicalSpace X] := (boundary X).ker

end ComplexGeometry.Singular
