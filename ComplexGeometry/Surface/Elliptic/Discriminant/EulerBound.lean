module

import ComplexGeometry.Surface.Elliptic.Discriminant.DiscriminantDegree
import ComplexGeometry.Fibration.Connected.CodiscreteFibers
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality

/-!
# Nonnegativity of the holomorphic Euler characteristic of an elliptic surface
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)

include f

omit [FiniteDimensional ℂ E] [T2Space X] [T2Space B] in
theorem base_properties : CompactSpace B ∧ ConnectedSpace B ∧ Nontrivial B := by
  have hb := f.holomorphic.continuous
  have hc : IsPreconnected (univ : Set B) := f.surjective.range_eq ▸ isPreconnected_range hb
  let b := Classical.choice f.nonempty
  have := nhdsNE_neBot_curve b
  have hne : ∀ᶠ c in 𝓝[≠] b, c ≠ b := self_mem_nhdsWithin
  obtain ⟨c,h⟩ := hne.exists
  let : PreconnectedSpace B := ⟨hc⟩
  exact ⟨f.surjective.compactSpace hb,⟨f.nonempty⟩,⟨⟨c,b,h⟩⟩⟩

/-- An effective divisor of degree twelve times the holomorphic Euler
characteristic, supported on critical values. -/
theorem exists_discriminantDivisor [CompactSpace B] (hm : IsRelativelyMinimal E p) :
    ∃ D : Function.locallyFinsupp B ℤ, 0 ≤ D ∧
      Function.support D ⊆ p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)} ∧
      CurveDivisor.degree D = 12 * structureEulerChar E X := by
  obtain ⟨h₁,h₂,h₃⟩ := f.base_properties
  obtain ⟨D⟩ := f.nonempty_periodData hm
  exact ⟨D.discriminantDivisor,D.discriminantDivisor_nonneg,
    D.support_discriminantDivisor_subset,D.degree_discriminantDivisor⟩

/-- A compact relatively minimal elliptic surface has nonnegative
holomorphic Euler characteristic. Singular and multiple fibers are allowed. -/
theorem structureEulerChar_nonneg (hm : IsRelativelyMinimal E p) :
    0 ≤ structureEulerChar E X := by
  obtain ⟨h₁,h₂,h₃⟩ := f.base_properties
  obtain ⟨D⟩ := f.nonempty_periodData hm
  have h := CurveDivisor.degree_nonneg D.discriminantDivisor_nonneg
  rw [D.degree_discriminantDivisor] at h
  omega

theorem structureEulerChar_eq_zero_of_submersion (hm : IsRelativelyMinimal E p)
    (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) : structureEulerChar E X = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := f.base_properties
  obtain ⟨D⟩ := f.nonempty_periodData hm
  exact D.euler_eq_zero_iff.mpr fun _ ↦ D.discriminant_ne_zero_of_regular (fun x _ ↦ hd x)

end ComplexGeometry.IsEllipticFibration
