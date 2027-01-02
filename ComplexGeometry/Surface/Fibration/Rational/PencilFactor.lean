module

import ComplexGeometry.Surface.Fibration.Rational.PencilDegree
import ComplexGeometry.Surface.Fibration.Rational.Regularity
import ComplexGeometry.Fibration.Stein.Factorization
import ComplexGeometry.LineBundle.Meromorphic.PencilMember
public import ComplexGeometry.LineBundle.Meromorphic.PencilMap
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
public import TauCeti.Analysis.Complex.RiemannSurface.Degree

/-!
# Factoring a free pencil through a submersion with rational fibers
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CurveDivisor

open scoped RiemannSphere

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι}
  (s t : L.sections) (h : commonZeros s t = ∅)
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] (d : finrank ℂ E = 2) (hm : IsMinimalSurface E M)
  (hn : (canonicalLine E M).intersectionNumber d L < 0)
  (ht : t ≠ 0) (hi : ∀ c : ℂ, s ≠ c • t)

include hm hn ht hi in
/-- The first map has connected fibers and the second recovers the
original pencil, whose members need not be connected. -/
theorem exists_rational_factor_of_negative_pencil :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : M → B) (r : B → RiemannSphere),
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ r ∧ r ∘ p = pencilMap s t h ∧ Surjective r ∧
      IsProperMap r ∧ (∀ z, (r ⁻¹' {z}).Finite) ∧
      (canonicalLine E M).intersectionNumber d L = -2 * (TauCeti.RiemannSurface.degree r : ℤ) ∧
      ∃ (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
        (hs : Surjective p), IsProperMap p ∧ (∀ b, IsConnected (p ⁻¹' {b})) ∧
        (∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) ∧
        ∀ b, (canonicalLine E M).intersectionNumber d ((line (point b)).pullback hp) = -2 ∧
          arithmeticGenus (fiberDivisorSection hp b) = 0 ∧
          fiberMultiplicity hp hs b = 1 ∧
          ∃ f : RiemannSphere → M, IsEmbeddedRationalCurve E f ∧
            range f = p ⁻¹' {b} ∧ HasNormalDegree E f 0 := by
  obtain ⟨B,c₁,c₂,c₃,hT,hC,hN,p,r,hp,hr,he,hs,hsr,hpr,hrr,hc,hfin,_⟩ :=
    exists_stein_factorization_curve (contMDiff_pencilMap s t h)
      (contMDiff_pencilMap s t h).continuous.isProperMap (surjective_pencilMap s t h ht hi)
  let hB := hs.compactSpace hp.continuous
  have hh (b : B) := regular_fiber_of_negative_degree hp hs hc d b (hm.isRelativelyMinimal p)
    (intersectionNumber_pencil_factor_neg s t h hp hr he d hn b)
  refine ⟨B,c₁,c₂,c₃,hT,hB,hC,hN,p,r,hr,he,hsr,hrr,hfin,?_,hp,hs,hpr,hc,
    fun x ↦ (hh (p x)).2.2.2.1 x rfl,?_⟩
  · obtain ⟨b⟩ := (inferInstance : Nonempty B)
    rw [intersectionNumber_pencil_factor s t h hp hr he d b, (hh b).1, mul_comm]
  intro b
  obtain ⟨hk,hg,hw,_,hf⟩ := hh b
  exact ⟨hk,hg,hw,hf⟩

end ComplexGeometry
