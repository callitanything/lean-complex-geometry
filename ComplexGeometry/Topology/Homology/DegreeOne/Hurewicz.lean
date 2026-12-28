module

public import ComplexGeometry.Topology.Homology.Singular.SingularMap
public import ComplexGeometry.Topology.Homology.Singular.SingularLoops

/-!
# First integral singular homology and the fundamental group

A loop represents its singular one-cycle. This map is natural and is an
abelianization on each path-connected space.
-/

@[expose] public noncomputable section

open Function

namespace ComplexGeometry

open Singular

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (o : X)

/-- The integral first Hurewicz homomorphism. -/
def hurewicz : FundamentalGroup X o →* Multiplicative (FirstHomology X) :=
  (AddMonoidHom.toMultiplicativeRight
    ((firstHomologyEquivCycles X).symm.toAddMonoidHom.comp
      ((abelianLoopEdge o).codRestrict (Cycles X) (loopEdge_cycle o)))).comp
    Group.Abelianization.of

theorem hurewicz_edge (a : FundamentalGroup X o) :
    (firstHomologyEquivCycles X (hurewicz o a).toAdd).val = pathEdge a.toPath := by
  exact congrArg Subtype.val ((firstHomologyEquivCycles X).apply_symm_apply
    ⟨pathEdge a.toPath, loopEdge_cycle o (Additive.ofMul (Group.Abelianization.of a))⟩)

/-- The Hurewicz homomorphism commutes with maps of pointed spaces. -/
theorem hurewicz_map (f : C(X, Y)) (a : FundamentalGroup X o) :
    FirstHomology.map f (hurewicz o a).toAdd =
      (hurewicz (f o) (FundamentalGroup.map f o a)).toAdd := by
  apply (firstHomologyEquivCycles Y).injective
  apply Subtype.ext
  rw [firstHomologyEquivCycles_map, hurewicz_edge, hurewicz_edge]
  obtain ⟨p, hp⟩ := Quotient.mk_surjective a.toPath
  have he : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = a :=
    congrArg FundamentalGroup.fromPath hp
  rw [← he]
  exact mapEdges_edge f p.toContinuousMap

theorem hurewicz_mapOfEq (f : C(X, Y)) {y : Y} (h : f o = y) (a : FundamentalGroup X o) :
    FirstHomology.map f (hurewicz o a).toAdd = (hurewicz y (FundamentalGroup.mapOfEq f h a)).toAdd := by
  subst y
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  exact hurewicz_map o f a

variable [PathConnectedSpace X]

/-- Hurewicz in degree one, in additive notation. -/
def firstHomologyEquivAbelianization : FirstHomology X ≃+ AbelianLoops o :=
  (firstHomologyEquivCycles X).trans (abelianLoopsEquivCycles o).symm

theorem firstHomologyEquivAbelianization_hurewicz (a : FundamentalGroup X o) :
    firstHomologyEquivAbelianization o (hurewicz o a).toAdd =
      Additive.ofMul (Group.Abelianization.of a) := by
  apply (abelianLoopsEquivCycles o).injective
  rw [firstHomologyEquivAbelianization, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  exact Subtype.ext (hurewicz_edge o a)

/-- The integral first Hurewicz map is onto and has precisely the
commutator subgroup as kernel. -/
theorem isAbelianization_hurewicz : Group.IsAbelianization (hurewicz o) := by
  let e := AddEquiv.toMultiplicativeLeft (firstHomologyEquivAbelianization o)
  have he : hurewicz o = e.symm.toMonoidHom.comp Group.Abelianization.of := by
    ext a
    exact (e.eq_symm_apply).mpr (firstHomologyEquivAbelianization_hurewicz o a)
  rw [he]
  exact (Group.Abelianization.isAbelianization_of _).mulEquiv_comp e.symm

theorem firstHomology_equiv_of_fundamentalGroup {A : Type*} [AddCommGroup A]
    (e : FundamentalGroup X o ≃* Multiplicative A) :
    Nonempty (FirstHomology X ≃+ A) := by
  have hid : Group.IsAbelianization (MonoidHom.id (Multiplicative A)) :=
    ⟨surjective_id, (MonoidHom.ker_id).trans (commutator_eq_bot _).symm⟩
  exact ⟨(firstHomologyEquivAbelianization o).trans
    (MulEquiv.toAdditiveLeft (hid.comp_mulEquiv e).mulEquiv)⟩

end ComplexGeometry
