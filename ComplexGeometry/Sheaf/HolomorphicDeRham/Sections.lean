module

public import ComplexGeometry.Surface.OneForm.DeRham.ExteriorLinearity
public import ComplexGeometry.Manifold.Germ.ScalarGerm
public import ComplexGeometry.Sheaf.Canonical.PowerModule

/-!
# Sections of the holomorphic cotangent sheaf in preferred frames
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicDeRham

open CategoryTheory Opposite Module

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U V : Opens X} {x : X}

open scoped Classical

/-- A representative on the ambient space. Its values off the open
set play no role in any derivative. -/
def representative {F : Type} [Zero F] (s : U → F) (x : X) : F :=
  if h : x ∈ U then s ⟨x,h⟩ else 0

theorem representative_apply {F : Type} [Zero F] (s : U → F) (hx : x ∈ U) :
    representative s x = s ⟨x,hx⟩ := dite_eq_left hx

theorem representative_restrict {F : Type} [Zero F] (s : V → F) (h : U ≤ V) (hx : x ∈ U) :
    representative (fun y : U ↦ s ⟨y.val,h y.property⟩) =ᶠ[𝓝 x] representative s := by
  filter_upwards [U.isOpen.eventually_mem hx] with y hy
  rw [representative_apply _ hy,representative_apply _ (h hy)]

variable (E U) in
/-- Holomorphic covectors over an open set. -/
def sections : Submodule ℂ (U → E →L[ℂ] ℂ) where
  carrier := {s | ∀ x ∈ U, RegularAt (representative s) x}
  zero_mem' := by
    intro x hx
    have h : RegularAt (fun _ : X ↦ (0 : E →L[ℂ] ℂ)) x := by
      change ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E →L[ℂ] ℂ) ∞ (fun _ : X ↦ 0) x
      exact contMDiffAt_const
    apply h.congr
    filter_upwards [U.isOpen.eventually_mem hx] with y hy
    rw [representative_apply _ hy]
    rfl
  add_mem' := by
    intro s t hs ht x hx
    apply ((hs x hx).add (ht x hx)).congr
    filter_upwards [U.isOpen.eventually_mem hx] with y hy
    rw [Pi.add_apply,representative_apply _ hy,representative_apply _ hy,representative_apply _ hy]
    rfl
  smul_mem' := by
    intro c s hs x hx
    apply ((hs x hx).smul c).congr
    filter_upwards [U.isOpen.eventually_mem hx] with y hy
    rw [Pi.smul_apply,representative_apply _ hy,representative_apply _ hy]
    rfl

theorem regular (s : sections E U) (hx : x ∈ U) :
    RegularAt (representative s.val) x := s.property x hx

theorem eventually_regular (s : sections E U) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, RegularAt (representative s.val) y :=
  (U.isOpen.eventually_mem hx).mono fun _ hy ↦ regular s hy

end ComplexGeometry.HolomorphicDeRham
