module

public import ComplexGeometry.Surface.Inoue.Upper.Family.Expansion
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Covering presentations over open sets in the parameter curve
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {B X E I : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace I] [ChartedSpace I X] {C : ModelWithCorners ℂ E I} {π : C(X, B)}

local notation "J" => (ModelWithCorners.prod 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ))

/-- Presentation of the full preimage of an open part of the base. The
projection has values in the ambient space to compare different patches. -/
structure UpperPatch (C : ModelWithCorners ℂ E I) (π : C(X, B)) where
  base : Opens B
  p : InouePlane × base → X
  onto : ∀ x, π x ∈ base → ∃ z, p z = x
  covering : IsCoveringMapOn p (π ⁻¹' (base : Set B))
  chart : IsLocalDiffeomorph J C ∞ p
  over : ∀ z, π (p z) = z.2.val
  orbits : ∀ b, ∃ H : Subgroup UpperAffine, UpperAffine.Expanding H ∧
    ∀ x y, p (x, b) = p (y, b) ↔ ∃ g : H, g • x = y

/-- The local presentations can have unrelated covering groups. -/
def IsLocallyUpperFamily (C : ModelWithCorners ℂ E I) (π : C(X, B)) : Prop :=
  ∀ b : B, ∃ P : UpperPatch C π, b ∈ P.base

namespace UpperPatch

variable (P : UpperPatch C π)

def region : Opens X := ⟨π ⁻¹' (P.base : Set B), P.base.isOpen.preimage π.continuous⟩

def toBase (x : P.region) : P.base := ⟨π x, x.property⟩

theorem mem (z : InouePlane × P.base) : π (P.p z) ∈ P.base := by
  rw [P.over]
  exact z.2.property

def cover (z : InouePlane × P.base) : P.region := ⟨P.p z, P.mem z⟩

def includeBase {V : Opens B} (h : V ≤ P.base) (z : InouePlane × V) : InouePlane × P.base :=
  (z.1, ⟨z.2.val, h z.2.property⟩)

theorem onto_includeBase {V : Opens B} (h : V ≤ P.base) (x : X) (hx : π x ∈ V) :
    ∃ z, P.p (P.includeBase h z) = x := by
  obtain ⟨⟨z, b⟩, rfl⟩ := P.onto x (h hx)
  have hb : b.val ∈ V := P.over (z, b) ▸ hx
  exact ⟨(z, ⟨b.val, hb⟩), rfl⟩

end UpperPatch

end ComplexGeometry
