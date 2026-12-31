module

public import ComplexGeometry.Topology.FiberBundle.LocalProduct.NormalizedProduct
public import Mathlib.Topology.Connected.PathConnected

/-!
# Following paths in a product chart
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open unitInterval

variable {X B F K : Type} [TopologicalSpace X] [TopologicalSpace B]
  [TopologicalSpace F] [TopologicalSpace K] {p : C(X, B)} {U V W : Set B}

/-- Follow a path in the base chart without changing the coordinates of a test map
into the terminal fiber. -/
theorem FiberProductChart.exists_coordinate_lift [PathConnectedSpace ↥U] {a b : B}
    (t : FiberProductChart p U ↥(p ⁻¹' {a})) {ha : a ∈ U} (ht : t.IsNormalized ha)
    (hb : b ∈ U) (g : C(K, ↥(p ⁻¹' U))) (hg : ∀ x, p (g x).val = b) :
    ∃ (γ : Path a b) (H : C(I × K, X)), (∀ s x, p (H (s, x)) = γ s) ∧
      (∀ x, H (0, x) = (t.coord (g x)).val) ∧ ∀ x, H (1, x) = (g x).val := by
  let α : Path (⟨a, ha⟩ : U) ⟨b, hb⟩ := (PathConnectedSpace.joined _ _).somePath
  let γ : Path a b := α.map continuous_subtypeVal
  let H : C(I × K, X) := ⟨fun q ↦ (t.e.symm (α q.1, t.coord (g q.2))).val, by
    apply continuous_subtypeVal.comp
    apply t.e.symm.continuous.comp
    exact (α.continuous.comp continuous_fst).prodMk
      (t.coord.continuous.comp (g.continuous.comp continuous_snd))⟩
  refine ⟨γ, H, ?_, ?_, ?_⟩
  · intro s x
    exact t.proj_slice (α s) (t.coord (g x))
  · intro x
    change (t.slice (α 0) (t.coord (g x))).val = (t.coord (g x)).val
    rw [α.source]
    exact ht _
  · intro x
    change (t.slice (α 1) (t.coord (g x))).val = (g x).val
    rw [α.target]
    exact congrArg Subtype.val (t.slice_coord ⟨b, hb⟩ (g x) (hg x))

end ComplexGeometry
