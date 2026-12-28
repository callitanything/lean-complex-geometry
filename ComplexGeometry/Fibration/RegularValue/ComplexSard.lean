module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Topology.Baire.Lemmas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Geometry.Manifold.Sard.Meagre
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# Sard's theorem for holomorphic maps

Restrict the scalars on the same charts and compare the two manifold
derivatives on vectors. Use the real theorem only on a Lindelöf subset
of the critical points. This also allows a local compactness argument
when the source of a proper map need not be second countable.
-/

public section

open Function Filter Set TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) ∞ N] {f : M → N}

theorem isMeagre_image_of_critical_mfderiv {s : Set M} [LindelofSpace s]
    (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f)
    (hs : ∀ x ∈ s, ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)) :
    IsMeagre (f '' s) := by
  let := FiniteDimensional.trans ℝ ℂ E
  let := FiniteDimensional.trans ℝ ℂ F
  let := IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ,E) ∞ M)
  let := IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ,F) ∞ N)
  have hr : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f := by
    simpa only [modelWithCornersSelf_restrictScalars] using hf.restrictScalars ℝ
  apply isMeagre_image_of_not_isRegularPoint (fun x _ ↦ hr x)
  intro x hx h
  apply hs x hx
  intro y
  obtain ⟨v,hv⟩ := isRegularPoint_iff.mp h y
  exact ⟨v, ((hf x).mdifferentiableAt (by simp) |>.mfderiv_modelWithCornersSelf_restrictScalars_apply
    ℝ v).symm.trans hv⟩

end ComplexGeometry
