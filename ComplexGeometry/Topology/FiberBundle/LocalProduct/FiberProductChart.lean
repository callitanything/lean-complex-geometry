module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Product charts for a continuous map
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]

/-- A product chart along all fibers over a subset of the base. -/
structure FiberProductChart (p : C(X, B)) (U : Set B) (F : Type) [TopologicalSpace F] where
  e : ↥(p ⁻¹' U) ≃ₜ ↥U × F
  fst : ∀ x, (e x).1.val = p x.val

/-- A local product at every point, with the fiber at that point as model. -/
def HasLocalProducts (p : C(X, B)) : Prop :=
  ∀ b, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ Nonempty (FiberProductChart p U ↥(p ⁻¹' {b}))

namespace FiberProductChart

variable {p : C(X, B)} {U : Set B} (t : FiberProductChart p U F)

/-- Fiber coordinate of a point. -/
def coord : C(↥(p ⁻¹' U), F) := ⟨fun x ↦ (t.e x).2, t.e.continuous.snd⟩

/-- Inclusion of a parametrized fiber into the tube. -/
def slice (b : U) : C(F, ↥(p ⁻¹' U)) :=
  ⟨fun w ↦ t.e.symm (b, w), t.e.symm.continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem proj_slice (b : U) (w : F) : p (t.slice b w).val = b.val := by
  have hh := t.fst (t.slice b w)
  simpa [slice] using hh.symm

@[simp] theorem coord_slice (b : U) (w : F) : t.coord (t.slice b w) = w := by
  change (t.e (t.e.symm (b,w))).2 = w
  rw [t.e.apply_symm_apply]

theorem slice_coord (b : U) (x : ↥(p ⁻¹' U)) (h : p x.val = b.val) :
    t.slice b (t.coord x) = x := by
  change t.e.symm (b, (t.e x).2) = x
  have hh : (t.e x).1 = b := Subtype.ext ((t.fst x).trans h)
  rw [← hh]
  exact t.e.symm_apply_apply x

theorem bijOn_slice (b : U) :
    BijOn (fun w ↦ (t.slice b w).val) univ (p ⁻¹' {b.val}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w _
    exact t.proj_slice b w
  · intro a _ c _ he
    have hh : t.slice b a = t.slice b c := Subtype.ext he
    have hc := congrArg t.coord hh
    simpa using hc
  · intro y hy
    let x : ↥(p ⁻¹' U) := ⟨y, by
      change p y ∈ U
      rw [show p y = b.val from hy]
      exact b.property⟩
    refine ⟨t.coord x, trivial, ?_⟩
    exact congrArg Subtype.val (t.slice_coord b x hy)

end FiberProductChart

end ComplexGeometry
