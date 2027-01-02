module

import ComplexGeometry.Fibration.Tube.Disc.FiniteRegularTube
import ComplexGeometry.Fibration.Tube.Disc.FiniteFromTube
import ComplexGeometry.Fibration.Plane.PunctureFinite
import ComplexGeometry.Fibration.Plane.OnePuncture
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import ComplexGeometry.Topology.FiberBundle.Exact.LocalProductLoops
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# Finite generation in the presence of a single exceptional value
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [PreconnectedSpace M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)
  (e : B ≃ₜ ℂ) (b : B)
  (hd : ∀ x, p x ≠ b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hc : ∀ y, y ≠ b → IsPreconnected (p ⁻¹' {y}))

include hp hpr hs e hd hc in
theorem moduleFinite_firstHomology_of_plane :
    Module.Finite ℤ (FirstHomology M) := by
  let V : Opens B := ⟨{b}ᶜ, isClosed_singleton.isOpen_compl⟩
  have hv (y : B) : y ∈ V ↔ y ≠ b := by simp [V]
  let c : B := e.symm (e b + 1)
  have hcb : c ≠ b := by
    intro he
    have hh := congrArg e he
    dsimp [c] at hh
    have hh' : e b + 1 = e b := by simpa only [Homeomorph.apply_symm_apply] using hh
    have hz : (1 : ℂ) = 0 := add_left_cancel (hh'.trans (add_zero (e b)).symm)
    exact one_ne_zero hz
  have hcV : c ∈ V := (hv c).mpr hcb
  let a : V := ⟨c, hcV⟩
  let : SecondCountableTopology B := e.secondCountableTopology
  let : Module.Finite ℤ (FirstHomology V) := moduleFinite_firstHomology_one_puncture e b hv
  obtain ⟨C⟩ := nonempty_planeCover_one_puncture e b hv a
  let : PathConnectedSpace V := C.pathConnectedSpace
  have hreg (x : M) (hx : p x ∈ V) : Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) :=
    hd x ((hv (p x)).mp hx)
  let : Module.Finite ℤ (FirstHomology (fiberTube hp.continuous V)) :=
    moduleFinite_firstHomology_regularTube hp hpr hs hreg a (hc c hcb)
  have hdisc : IsDiscrete (V : Set B)ᶜ := by
    change IsDiscrete ({b}ᶜ : Set B)ᶜ
    simpa using (Set.finite_singleton b).isDiscrete
  obtain ⟨x, hx⟩ := hs c
  have hn : (fiberTube hp.continuous V : Set M).Nonempty := by
    refine ⟨x, ?_⟩
    change p x ∈ V
    rw [hx]
    exact hcV
  exact moduleFinite_firstHomology_of_tube hp hdisc hn

end ComplexGeometry
