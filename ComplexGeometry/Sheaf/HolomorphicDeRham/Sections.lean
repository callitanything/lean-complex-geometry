module

public import ComplexGeometry.Surface.OneForm.DeRham.ExteriorLinearity
public import ComplexGeometry.Sheaf.HolomorphicDeRham.Representative
public import ComplexGeometry.Surface.OneForm.DeRham.Chart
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
