module

import ComplexGeometry.Fibration.Plane.OnePunctureFiber
public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap

/-!
# The inclusion of any regular fiber over a plane with at most one critical value
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (b : B)
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [PreconnectedSpace M]
  [T2Space M] (e : B ≃ₜ ℂ) (hpr : IsProperMap p)
  (hs : Surjective p)

include hp e hpr hs in
theorem surjective_rationalHomology_fiber_plane
    (hd : ∀ x, p x ≠ b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (a : B) (ha : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (hc : IsPreconnected (p ⁻¹' {a})) :
    Surjective (RationalHomology.map (ContinuousMap.subtypeVal (p ⁻¹' {a})) 1) := by
  have hex : ∃ c : B, a ≠ c ∧
      ∀ x, p x ≠ c → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := by
    by_cases hab : a = b
    · let c : B := e.symm (e a + 1)
      have hac : a ≠ c := by
        intro h
        have he := congrArg e h
        dsimp [c] at he
        have h1 : e a + 1 = e a + 0 := by simpa using he.symm
        exact one_ne_zero (add_left_cancel h1)
      refine ⟨c, hac, ?_⟩
      intro x _
      by_cases hx : p x = a
      · exact ha x hx
      · exact hd x (by simpa [hab] using hx)
    · exact ⟨b, hab, hd⟩
  obtain ⟨c, hac, hreg⟩ := hex
  let V : Opens B := ⟨{c}ᶜ, isOpen_compl_singleton⟩
  have hv : ∀ y, y ∈ V ↔ y ≠ c := fun _ ↦ Iff.rfl
  exact surjective_rationalHomology_fiber_of_one_puncture hp c e hpr hv hs
    ⟨a, (hv a).mpr hac⟩ (fun x hx ↦ hreg x ((hv (p x)).mp hx)) hc

end ComplexGeometry
