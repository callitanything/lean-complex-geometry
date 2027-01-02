module

import ComplexGeometry.Manifold.Submersion.SubmersionSection
import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# The open set of regular values of a proper holomorphic map

Critical points are closed, and properness makes their image closed.
The unrestricted map may have singular fibers.
-/

@[expose] public noncomputable section

open Function Module Set IsManifold TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {F D E : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

variable {M B : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]

variable (e : E ≃ₗ[ℂ] F × D) {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p) (hpr : IsProperMap p)

include e hpr hp in
theorem isOpen_regular_values :
    IsOpen {b : B | ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x)} := by
  classical
  have hc := (isOpen_setOf_surjective_mfderiv e hp).isClosed_compl
  have hi := hpr.isClosedMap _ hc
  convert hi.isOpen_compl using 1
  ext b
  simp only [mem_ofPred_eq, mem_compl_iff, mem_image]
  push Not
  constructor
  · intro h x hx heq
    exact hx (h x heq)
  · intro h x heq
    by_contra hx
    exact h x hx heq

/-- The regular values, including points outside the image. -/
def regularValueOpen : Opens B :=
  ⟨_, isOpen_regular_values e hp hpr⟩

theorem mem_regularValueOpen (b : B) :
    b ∈ regularValueOpen e hp hpr ↔
      ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x) := by
  rfl

theorem surjective_mfderiv_regularProjection
    (x : fiberTube hp.continuous (regularValueOpen e hp hpr)) :
    Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D)
      (tubeProjection hp.continuous (regularValueOpen e hp hpr)) x) := by
  exact surjective_mfderiv_tubeProjection hp x
    ((mem_regularValueOpen e hp hpr _).mp x.property x.val rfl)

end ComplexGeometry
