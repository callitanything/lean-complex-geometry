module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Constructions

/-!
# The quotient by connected components of fibers
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped Topology

namespace ComplexGeometry

open Topology TopologicalSpace

variable {X B : Type*} [TopologicalSpace X]

/-- Two points are equivalent when the components of their respective
fibers are the same subset of the source. -/
def FiberComponentSpace (p : X → B) :=
  Quotient (Setoid.ker (fun x ↦ connectedComponentIn (p ⁻¹' {p x}) x))

namespace FiberComponentSpace

variable (p : X → B)

instance instTopology : TopologicalSpace (FiberComponentSpace p) :=
  inferInstanceAs (TopologicalSpace (Quotient (Setoid.ker
    (fun x ↦ connectedComponentIn (p ⁻¹' {p x}) x))))

def project (x : X) : FiberComponentSpace p := Quotient.mk (Setoid.ker (fun y ↦ connectedComponentIn (p ⁻¹' {p y}) y)) x

theorem surjective_project : Surjective (project p) := Quotient.mk_surjective

theorem isQuotientMap_project : IsQuotientMap (project p) := isQuotientMap_quotient_mk'

theorem continuous_project : Continuous (project p) := (isQuotientMap_project p).continuous

theorem project_eq_iff {x y : X} :
    project p y = project p x ↔ y ∈ connectedComponentIn (p ⁻¹' {p x}) x := by
  constructor
  · intro h
    have he : connectedComponentIn (p ⁻¹' {p y}) y = connectedComponentIn (p ⁻¹' {p x}) x :=
      Quotient.exact h
    rw [← he]
    exact mem_connectedComponentIn rfl
  · intro hy
    have h : p y = p x := connectedComponentIn_subset _ _ hy
    apply Quotient.sound
    change connectedComponentIn (p ⁻¹' {p y}) y = connectedComponentIn (p ⁻¹' {p x}) x
    rw [h]
    exact (connectedComponentIn_eq hy).symm

theorem fiber_project (x : X) :
    project p ⁻¹' {project p x} = connectedComponentIn (p ⁻¹' {p x}) x :=
  Set.ext fun _ ↦ project_eq_iff p

theorem isConnected_fiber_project (z : FiberComponentSpace p) :
    IsConnected (project p ⁻¹' {z}) := by
  obtain ⟨x,rfl⟩ := surjective_project p z
  rw [fiber_project]
  exact isConnected_connectedComponentIn_iff.mpr rfl

def base : FiberComponentSpace p → B :=
  Quotient.lift (s := Setoid.ker (fun y ↦ connectedComponentIn (p ⁻¹' {p y}) y)) p fun x y h ↦
    connectedComponentIn_subset _ _ ((project_eq_iff p (y := x) (x := y)).mp (Quotient.sound h))

@[simp] theorem base_project (x : X) : base p (project p x) = p x := rfl

theorem surjective_base (hs : Surjective p) : Surjective (base p) := by
  intro b
  obtain ⟨x,rfl⟩ := hs b
  exact ⟨project p x,rfl⟩

theorem continuous_base [TopologicalSpace B] (hp : Continuous p) : Continuous (base p) :=
  (isQuotientMap_project p).continuous_iff.mpr hp

instance instCompactSpace [CompactSpace X] : CompactSpace (FiberComponentSpace p) :=
  (surjective_project p).compactSpace (continuous_project p)

instance instConnectedSpace [ConnectedSpace X] : ConnectedSpace (FiberComponentSpace p) :=
  (surjective_project p).connectedSpace (continuous_project p)

end FiberComponentSpace

end ComplexGeometry
