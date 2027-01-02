module

public import ComplexGeometry.Topology.Winding.DiscWinding
public import ComplexGeometry.Topology.Homology.DegreeOne.Hurewicz
import ComplexGeometry.Fibration.PuncturedDisc.PuncturedDiscLift

/-!
# Homology classes of meridians

Allow a target in any universe. Conjugate a loop before mapping it
and compare the resulting singular cycles in the target.
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Singular

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem exists_hurewicz_map_eq_of_pathConnected [PathConnectedSpace X]
    (f : C(X,Y)) (x y : X) (a : FundamentalGroup X y) :
    ∃ b : FundamentalGroup X x,
      (hurewicz (f x) (FundamentalGroup.map f x b)).toAdd =
        (hurewicz (f y) (FundamentalGroup.map f y a)).toAdd := by
  let γ := PathConnectedSpace.somePath x y
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  have ha := congrArg FundamentalGroup.fromPath hp
  change FundamentalGroup.fromPath (.mk p) = a at ha
  subst a
  refine ⟨.of (.mk ((γ.trans p).trans γ.symm)), ?_⟩
  apply (firstHomologyEquivCycles Y).injective
  apply Subtype.ext
  rw [hurewicz_edge,hurewicz_edge]
  change edge (((γ.trans p).trans γ.symm).map f.continuous).toContinuousMap =
    edge (p.map f.continuous).toContinuousMap
  rw [Path.map_trans,Path.map_trans,← Path.map_symm,edge_trans,edge_trans,edge_symm]
  abel

namespace UpperDisc

/-- The image of the counterclockwise generator in integral homology. -/
def meridian (f : C(disc,X)) : FirstHomology X :=
  (hurewicz (f (proj start)) (FundamentalGroup.map f (proj start) generator)).toAdd

theorem exists_zsmul_meridian (f : C(disc,X)) (y : disc) (a : FundamentalGroup disc y) :
    ∃ n : ℤ, (hurewicz (f y) (FundamentalGroup.map f y a)).toAdd = n • meridian f := by
  obtain ⟨b,h⟩ := exists_hurewicz_map_eq_of_pathConnected f (proj start) y a
  obtain ⟨n,rfl⟩ := exists_zpow_generator b
  refine ⟨n,?_⟩
  rw [← h,map_zpow,map_zpow]
  rfl

theorem zero_iff_meridian {A : Type*} [AddCommGroup A] (L : FirstHomology X →+ A)
    (f : C(disc,X)) :
    (∀ y, ∀ a : FundamentalGroup disc y,
      L (hurewicz (f y) (FundamentalGroup.map f y a)).toAdd = 0) ↔ L (meridian f) = 0 := by
  refine ⟨fun h ↦ h _ _,fun h y a ↦ ?_⟩
  obtain ⟨n,he⟩ := exists_zsmul_meridian f y a
  rw [he,map_zsmul,h,smul_zero]

end UpperDisc

end ComplexGeometry
