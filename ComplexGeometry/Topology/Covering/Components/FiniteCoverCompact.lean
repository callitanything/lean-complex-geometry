module
public import ComplexGeometry.Topology.Covering.Quotient.CoverSeparation
public import ComplexGeometry.Topology.Map.LocalHomeomorphism.FiniteFibers
public import Mathlib.Topology.Homotopy.Lifting

/-! # Compactness of a covering with a finite fiber -/

public noncomputable section
open Set Function
open scoped Topology
namespace ComplexGeometry

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [CompactSpace X] [PathConnectedSpace X]
  {π : Y → X} (hπ : IsCoveringMap π) (y₀ : Y)
  (hfin : Finite {y : Y // π y = π y₀})

include hπ hfin in
/-- A covering of a compact path-connected Hausdorff space is compact if one fiber is finite. -/
theorem compactSpace_of_covering_finite_fiber : CompactSpace Y := by
  let : T2Space Y := t2Space_of_coveringMap hπ
  let : Finite {y : Y // π y = π y₀} := hfin
  let : Nonempty {y : Y // π y = π y₀} := ⟨⟨y₀,rfl⟩⟩
  let d := Nat.card {y : Y // π y = π y₀}
  have hd : 0 < d := Nat.card_pos
  have hcard (x : X) : Nat.card {y : Y // π y = x} = d := by
    let γ : Path.Homotopic.Quotient (π y₀) x := .mk (PathConnectedSpace.somePath _ _)
    let e := Equiv.ofBijective (hπ.monodromy γ) (hπ.monodromy_bijective γ)
    exact (Nat.card_congr e).symm
  exact compactSpace_of_constant_card hπ.isLocalHomeomorph hd hcard
end ComplexGeometry
