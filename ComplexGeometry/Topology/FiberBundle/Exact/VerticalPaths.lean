module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# Projected and vertical loops at a point of a fiber
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] (p : C(X, B))
  {a : B} (x : ↥(p ⁻¹' {a}))

private theorem mapOfEq_eq_one_iff_nullhomotopic_aux {x : X} {a : B}
    (hx : p x = a) (γ : Path x x) :
    FundamentalGroup.mapOfEq p hx
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 ↔
        (γ.map p.continuous).Homotopic (Path.refl (p x)) := by
  subst a
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map p.continuous)) =
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl (p x))) ↔ _
  constructor
  · intro h
    exact Quotient.exact (congrArg FundamentalGroup.toPath h)
  · intro h
    exact congrArg FundamentalGroup.fromPath (Quotient.sound h)

theorem mapOfEq_eq_one_iff_nullhomotopic (γ : Path x.val x.val) :
    FundamentalGroup.mapOfEq p (show p x.val = a from x.property)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 ↔
        (γ.map p.continuous).Homotopic (Path.refl (p x.val)) := by
  exact mapOfEq_eq_one_iff_nullhomotopic_aux p x.property γ

theorem exists_fundamentalGroup_of_vertical_path (γ : Path x.val x.val)
    (hγ : γ.map p.continuous = Path.refl (p x.val)) :
    ∃ k : FundamentalGroup ↥(p ⁻¹' {a}) x,
      FundamentalGroup.map (ContinuousMap.subtypeVal (p ⁻¹' {a})) x k =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
  have hpoint (u : unitInterval) : p (γ u) = a := by
    have hh := congrArg (fun δ : Path (p x.val) (p x.val) ↦ δ u) hγ
    exact hh.trans x.property
  let δ : Path x x := {
    toFun := fun u ↦ ⟨γ u, hpoint u⟩
    continuous_toFun := γ.continuous.subtype_mk _
    source' := Subtype.ext γ.source
    target' := Subtype.ext γ.target }
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ), ?_⟩
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (δ.map (ContinuousMap.subtypeVal (p ⁻¹' {a})).continuous)) = _
  congr 2

theorem mapOfEq_map_subtypeVal_eq_one (k : FundamentalGroup ↥(p ⁻¹' {a}) x) :
    FundamentalGroup.mapOfEq p (show p x.val = a from x.property)
      (FundamentalGroup.map (ContinuousMap.subtypeVal (p ⁻¹' {a})) x k) = 1 := by
  obtain ⟨γ, hγ⟩ := Quotient.mk_surjective k.toPath
  have hk : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = k :=
    congrArg FundamentalGroup.fromPath hγ
  rw [← hk]
  change FundamentalGroup.mapOfEq p x.property
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (γ.map (ContinuousMap.subtypeVal (p ⁻¹' {a})).continuous))) = 1
  apply (mapOfEq_eq_one_iff_nullhomotopic p x _).mpr
  have he : ((γ.map (ContinuousMap.subtypeVal (p ⁻¹' {a})).continuous).map p.continuous) =
      Path.refl (p x.val) := by
    ext u
    exact (γ u).property.trans x.property.symm
  change ((γ.map (ContinuousMap.subtypeVal (p ⁻¹' {a})).continuous).map p.continuous).Homotopic _
  rw [he]
  exact Path.Homotopic.refl _

end ComplexGeometry
