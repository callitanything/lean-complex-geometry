module

import ComplexGeometry.Manifold.Canonical.Section.PowerDescent
public import ComplexGeometry.Manifold.Canonical.Ring.PowerTransfer

/-!
# Descent under a family of deck transformations

It suffices to check equality of pulled-back tensors for a family that acts
transitively in each fiber. The family need not be indexed without repetitions.
-/

public section

open Function
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y] {π : X → Y}

/-- The same criterion covers positive and negative powers. -/
theorem exists_power_descent_iff_invariant
    (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) (hs : Surjective π)
    {G : Type*} (A : G → X → X) (ha : ∀ g, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (A g))
    (hπa : ∀ g, π ∘ A g = π) (ht : ∀ x y, π x = π y → ∃ g, A g x = y)
    {m : ℤ} {f : X → ℂ} (hf : f ∈ canonicalPower E X m) :
    (∃! s : Y → ℂ, s ∈ canonicalPower E Y m ∧ powerPullback E π m s = f) ↔
      ∀ g, powerPullback E (A g) m f = f := by
  have hπsmooth : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π :=
    (fun x ↦ (hπ x).contMDiffAt)
  constructor
  · rintro ⟨s, ⟨hs', hsf⟩, huniq⟩ g
    rw [← hsf, ← powerPullback_comp (ha g) hπsmooth, hπa g]
  · intro hinv
    apply (exists_power_descent_iff hπ hs hf).2
    intro x y hxy
    obtain ⟨g, hg⟩ := ht x y hxy
    subst y
    have h := congrFun (hinv g) x
    simp only [powerPullback] at h
    have hj := mapJacobian_comp (ha g).contMDiffAt (hπ (A g x)).contMDiffAt
    rw [hπa g] at hj
    rw [← hxy] at hj ⊢
    have hJ : mapJacobian E π x (π x) x ≠ 0 :=
      mapJacobian_ne_zero (hπ x) (mem_chart_source E x) (mem_chart_source E (π x))
    have hJA : mapJacobian E (A g) x (A g x) x ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hj
      exact hJ hj
    have hJB : mapJacobian E π (A g x) (π (A g x)) (A g x) ≠ 0 :=
      mapJacobian_ne_zero (hπ (A g x)) (mem_chart_source E (A g x))
        (mem_chart_source E (π (A g x)))
    rw [← hxy] at hJB
    rw [← h, hj, mul_zpow]
    field_simp

end ComplexGeometry
