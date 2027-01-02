module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# The monodromy quotient of a connected regular covering
-/

public section

open Function Set

namespace ComplexGeometry

theorem exists_surjective_monodromy {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [Group G] [MulAction G X] {p : X → Y}
    (hp : IsQuotientCoveringMap p G) (y : Y) :
    ∃ (x : X) (h : p x = y) (χ : FundamentalGroup Y y →* G),
      Surjective χ ∧ χ.ker = (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ h).range := by
  obtain ⟨x, hx⟩ := hp.surjective y
  let e : p ⁻¹' {y} := ⟨x, hx⟩
  let φ := hp.fundamentalGroupToMulOpposite e
  let a := (MulEquiv.inv' G).symm
  refine ⟨x, hx, a.toMonoidHom.comp φ, a.surjective.comp
    (hp.fundamentalGroupToMulOpposite_surjective e), ?_⟩
  have hk : (a.toMonoidHom.comp φ).ker = φ.ker := by
    ext g
    simp [MonoidHom.mem_ker]
  exact hk.trans ((hp.ker_fundamentalGroupToMulOpposite e).trans (hp.ker_monodromyPerm e))

end ComplexGeometry
