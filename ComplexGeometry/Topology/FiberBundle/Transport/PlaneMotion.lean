module

public import ComplexGeometry.Topology.FiberBundle.Transport.FiberMotion
import ComplexGeometry.Topology.FiberBundle.Transport.ProductTransport
import ComplexGeometry.Topology.FiberBundle.LocalProduct.GlobalCoordinates
public import Mathlib.Analysis.Complex.Basic
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberProductChart

/-!
# Global fiber coordinates along a plane map
-/

@[expose] public noncomputable section

open Function Set Filter
open scoped Topology

namespace ComplexGeometry

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  [T2Space X] {p : C(X,B)} {u : ℂ → B}

/-- The existing transport theorem works over the entire complex plane,
even when the map to the base has many sheets. -/
theorem HasLocalProducts.nonempty_fiberMotion (h : HasLocalProducts p) (hu : Continuous u)
    [CompactSpace ↥(p ⁻¹' {u 0})] :
    Nonempty (FiberMotion p u ↥(p ⁻¹' {u 0})) := by
  classical
  choose U ho hc ht using h
  let F := ↥(p ⁻¹' {u 0})
  let T (b : B) : FiberTransport
      (fun c (e : F → X) ↦ BijOn e univ (p ⁻¹' {c})) (U b) :=
    ((ht b).some.nonempty_transport (ho b) _).some
  have hv : BijOn (Subtype.val : F → X) univ (p ⁻¹' {u 0}) :=
    ⟨fun x _ ↦ x.property, fun _ _ _ _ hxy ↦ Subtype.ext hxy,
      fun x hx ↦ ⟨⟨x,hx⟩,trivial,rfl⟩⟩
  obtain ⟨e,he,hb⟩ := exists_global_fiber_coordinates hu ho
    (fun b ↦ ⟨b,hc b⟩) T continuous_subtypeVal hv
  refine ⟨⟨⟨uncurry e,he⟩,fun z x ↦ (hb z).1 (mem_univ x),fun z ↦ ?_⟩⟩
  apply isHomeomorph_iff_continuous_bijective.mpr
  refine ⟨(he.comp (continuous_const.prodMk continuous_id)).subtype_mk _,?_,?_⟩
  · intro x y hxy
    exact (hb z).2.1 (mem_univ x) (mem_univ y) (congrArg Subtype.val hxy)
  · intro y
    obtain ⟨x,_,hx⟩ := (hb z).2.2 y.property
    exact ⟨x,Subtype.ext hx⟩

end ComplexGeometry
