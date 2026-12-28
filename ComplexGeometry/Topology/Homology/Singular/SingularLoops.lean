module

public import ComplexGeometry.Topology.Homology.Singular.SingularEdge
public import ComplexGeometry.Topology.Homology.Singular.SingularClosing

/-!
# The degree-one Hurewicz map in edge coordinates

The class of a loop in the group of edges modulo triangle boundaries
only depends on its homotopy class. The resulting homomorphism factors
through the abelianization.
-/

@[expose] public noncomputable section

open Function Set unitInterval

namespace ComplexGeometry.Singular

variable {X : Type*} [TopologicalSpace X] {x y z : X}

def pathEdge : Path.Homotopic.Quotient x y → EdgeQuotient X :=
  Quotient.lift (fun p : Path x y ↦ edge p.toContinuousMap) (fun _ _ h ↦ edge_eq_of_homotopic h)

@[simp] theorem pathEdge_mk (p : Path x y) :
    pathEdge (Path.Homotopic.Quotient.mk p) = edge p.toContinuousMap := rfl

theorem pathEdge_trans (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    pathEdge (p.trans q) = pathEdge p + pathEdge q := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk q => exact edge_trans p q

@[simp] theorem boundary_pathEdge (p : Path.Homotopic.Quotient x y) :
    boundary X (pathEdge p) = FreeAddCommGroup.of y - FreeAddCommGroup.of x := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p => simp

variable (o : X)

/-- Send a loop to its class modulo triangle boundaries. The fundamental
group uses the opposite order for composition of paths. -/
def loopEdge : FundamentalGroup X o →* Multiplicative (EdgeQuotient X) where
  toFun a := Multiplicative.ofAdd (pathEdge a.toPath)
  map_one' := by
    change edge (ContinuousMap.const I o) = 0
    exact edge_const _
  map_mul' a b := by
    change pathEdge (b.toPath.trans a.toPath) = pathEdge a.toPath + pathEdge b.toPath
    rw [pathEdge_trans, add_comm]

def abelianLoopEdge : AbelianLoops o →+ EdgeQuotient X :=
  MonoidHom.toAdditiveLeft (Group.Abelianization.lift (loopEdge o))

theorem abelianLoopEdge_of (a : FundamentalGroup X o) :
    abelianLoopEdge o (Additive.ofMul (Group.Abelianization.of a)) = pathEdge a.toPath := rfl

@[simp] theorem abelianLoopEdge_loopClass (p : Path o o) :
    abelianLoopEdge o (loopClass p) = edge p.toContinuousMap := rfl

theorem exists_loopClass (x : AbelianLoops o) : ∃ p : Path o o, loopClass p = x := by
  obtain ⟨a, ha⟩ := Group.Abelianization.surjective_of (FundamentalGroup X o) x.toMul
  obtain ⟨p, hp⟩ := Quotient.mk_surjective a.toPath
  refine ⟨p, ?_⟩
  have he : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = a :=
    congrArg FundamentalGroup.fromPath hp
  rw [loopClass, he, ha]
  rfl

theorem loopEdge_cycle (a : AbelianLoops o) : abelianLoopEdge o a ∈ Cycles X := by
  obtain ⟨p, rfl⟩ := exists_loopClass o a
  change boundary X (abelianLoopEdge o (loopClass p)) = 0
  simp

variable (P : ∀ x : X, Path o x)

theorem closeChains_abelianLoopEdge (a : AbelianLoops o) :
    closeChains P (abelianLoopEdge o a) = a := by
  obtain ⟨p, rfl⟩ := exists_loopClass o a
  rw [abelianLoopEdge_loopClass, closeChains, liftEdge_edge, closeEdge_path, closePath_loop]

/-- The correction for closing a chain is a function of its endpoint
boundary. In particular it vanishes on cycles. -/
theorem abelianLoopEdge_closeChains (a : EdgeQuotient X) :
    abelianLoopEdge o (closeChains P a) = a -
      FreeAddCommGroup.lift (fun x ↦ edge (P x).toContinuousMap) (boundary X a) := by
  let t := FreeAddCommGroup.lift (fun x ↦ edge (P x).toContinuousMap)
  have he : (abelianLoopEdge o).comp (closeChains P) =
      AddMonoidHom.id (EdgeQuotient X) - t.comp (boundary X) := by
    apply edge_hom_ext
    intro u
    change abelianLoopEdge o (closeChains P (edge u)) = edge u - t (boundary X (edge u))
    rw [closeChains, liftEdge_edge, closeEdge, closePath, abelianLoopEdge_loopClass,
      edge_trans, edge_trans, edge_symm, boundary_edge, map_sub]
    simp only [t, FreeAddCommGroup.lift_apply_of, edgePath]
    abel
  exact DFunLike.congr_fun he a

/-- A loop, regarded as a cycle, computes an isomorphism from the
abelianization. The inverse closes each edge at the base point. -/
def abelianLoopsEquivCycles [PathConnectedSpace X] : AbelianLoops o ≃+ Cycles X where
  toFun a := ⟨abelianLoopEdge o a, loopEdge_cycle o a⟩
  invFun c := closeChains (PathConnectedSpace.somePath o) c.val
  map_add' a b := Subtype.ext (map_add (abelianLoopEdge o) a b)
  left_inv := closeChains_abelianLoopEdge o (PathConnectedSpace.somePath o)
  right_inv c := by
    apply Subtype.ext
    change abelianLoopEdge o (closeChains _ c.val) = c.val
    have hc : boundary X c.val = 0 := c.property
    rw [abelianLoopEdge_closeChains, hc, map_zero, sub_zero]

end ComplexGeometry.Singular
