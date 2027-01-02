module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Regularity of a parameter in a submersive pair
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X T : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace T] [ChartedSpace ℂ T]

theorem surjective_mfderiv_snd_of_pair
    {f : X → T} {p : X → ℂ} {x : X}
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f) (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
    (hd : Surjective (mfderiv 𝓘(ℂ, E) (𝓘(ℂ).prod 𝓘(ℂ)) (fun y ↦ (f y, p y)) x)) :
    Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := by
  rw [mfderiv_prodMk ((hf x).mdifferentiableAt (by simp))
    ((hp x).mdifferentiableAt (by simp))] at hd
  intro w
  obtain ⟨v, hv⟩ := hd (0, w)
  exact ⟨v, congrArg Prod.snd hv⟩

end ComplexGeometry
