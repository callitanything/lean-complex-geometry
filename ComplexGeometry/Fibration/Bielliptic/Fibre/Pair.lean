module

public import ComplexGeometry.Torus.Albanese.Factorization
public import ComplexGeometry.Manifold.Submersion.PairSubmersion
public import ComplexGeometry.Fibration.RegularFibre.Basic

/-!
# A holomorphic pair with bi-elliptic fibres away from zero
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E F : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {K : Submodule ℤ ℂ} [DiscreteTopology K]

/-- A pair with regular bi-elliptic fibres and an elliptic Albanese
factorization over every nonzero value of the first map. The pair in
the submersion condition is ordered with the elliptic coordinate first. -/
structure IsBiellipticPairOffZero (e : E ≃ₗ[ℂ] F × ℂ)
    (s : X → ℂ) (x : X → EllipticQuotient K) : Prop where
  parameter : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ s
  elliptic : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ x
  submersion : ∀ r, s r ≠ 0 →
    Surjective (mfderiv 𝓘(ℂ, E) (𝓘(ℂ).prod 𝓘(ℂ)) (fun y ↦ (x y, s y)) r)
  fibres : ∀ z, z ≠ 0 → z ∈ Set.range s →
    ∃ h : ∀ r, s r = z → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) s r),
      let A := regularFibreAtlas e parameter z h
      letI := A.chartedSpace
      IsBiellipticSurface F ↥(s ⁻¹' {z}) ∧
        FactorsThroughEllipticAlbanese F (fun r : s ⁻¹' {z} ↦ x r.val)

theorem IsBiellipticPairOffZero.regular {e : E ≃ₗ[ℂ] F × ℂ} {s : X → ℂ}
    {x : X → EllipticQuotient K} (h : IsBiellipticPairOffZero e s x)
    (r : X) (hr : s r ≠ 0) :
    Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) s r) := by
  exact surjective_mfderiv_snd_of_pair h.elliptic h.parameter (h.submersion r hr)

end ComplexGeometry
