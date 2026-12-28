module

public import ComplexGeometry.LineBundle.Picard.CountableVertical
public import ComplexGeometry.LineBundle.Log.LogScalarRange
public import ComplexGeometry.LineBundle.Exponential.ExponentiateCech
public import ComplexGeometry.LineBundle.Log.LogTrivial
public import ComplexGeometry.Manifold.Topology.CompactHomology

/-!
# Detecting first holomorphic cohomology on the general fibres
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped RiemannSphere

variable {E F : Type*} {M : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [PreconnectedSpace M] [CompactSpace M]
  {p : M → RiemannSphere} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {S : Set RiemannSphere} (hs : S.Finite)
  (hd : ∀ b ∉ S, ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hconn : ∀ b ∉ S, IsConnected (p ⁻¹' {b}))

include hs hconn

/-- Restrictions outside any prescribed finite exceptional set detect
first holomorphic cohomology. There is no assumption of constant fibre
cohomology dimension or of vanishing Betti numbers. -/
theorem eq_zero_of_holomorphicCohomologyPullback_fibres
    (x : holomorphicCohomology E M 1)
    (hx : ∀ b, ∀ hb : b ∉ S,
      let A := regularFibreAtlas e hp b (hd b hb)
      letI := A.chartedSpace
      holomorphicCohomologyPullback A.contMDiff_val 1 x = 0) :
    x = 0 := by
  classical
  choose L u hu using fun z : ℂ ↦ LineCocycle.exists_logAtlas_holomorphicClass (z • x)
  have ht : ∀ z b, ∀ hb : b ∉ S, (L z).IsTrivialOnRegularFibre e hp b (hd b hb) := by
    intro z b hb
    let A := regularFibreAtlas e hp b (hd b hb)
    let := A.chartedSpace
    let := A.isManifold
    apply (u z).isTrivial_pullback_of_zero A.contMDiff_val
    rw [hu z, map_smul, hx b hb, smul_zero]
  have hr := countable_picardClasses_trivialOnRegularFibres e hp hp.continuous.isProperMap hs hd hconn L ht
  apply LineCocycle.LogAtlas.eq_zero_of_countable_picardClasses (E := E) (M := M) ?_ u hu hr
  change bettiNumber M 1 ≠ ⊤
  rw [bettiNumber_eq_finrank_rationalCohomology_compact E M 1]
  simp

end ComplexGeometry
