module

import ComplexGeometry.Sheaf.Period.Rational.ParallelEdge
import ComplexGeometry.Fibration.Plane.PunctureCover
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic
public import ComplexGeometry.Topology.FiberBundle.Parallel.ParallelFiberClasses
import ComplexGeometry.Fibration.Plane.PunctureChart

/-!
# Realization on all fibers over a finitely punctured sphere
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {S : Set RiemannSphere} (hs : S.Finite) (hn : S.Nonempty)
  (hd : ∀ x, p x ∉ S → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hsurj : Surjective p)
  (hb₁ : firstBettiNumber X = 0) (hb₂ : bettiNumber X 2 = 0)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ)

include hp hs hn hd hsurj hb₁ hb₂

/-- Use the level-set manifold structure from the submersion theorem to evaluate
one global section at all points outside the finite set. -/
theorem exists_section_parallelFiberClasses_sphere
    (c : parallelFiberClasses (⟨p, hp.continuous⟩ : C(X, RiemannSphere))
      ⟨Sᶜ, hs.isClosed.isOpen_compl⟩ 1) :
    ∃ s : moduleCohomology (holomorphicFirstDirectImage hp) 0,
      ∀ (b : RiemannSphere) (hb : b ∉ S),
        let A := regularFiberAtlas e hp b (fun x hx ↦ hd x (hx.symm ▸ hb))
        letI := A.chartedSpace
        letI : CompactSpace ↥(p ⁻¹' {b}) :=
          isCompact_iff_compactSpace.mp (hp.continuous.isProperMap.isCompact_preimage isCompact_singleton)
        holomorphicFirstValue hp A.contMDiff_val (b := b) (fun z ↦ z.property) s =
          rationalToHolomorphic F ↥(p ⁻¹' {b}) 1 (c.val ⟨b, hb⟩) := by
  let U : Opens RiemannSphere := ⟨Sᶜ, hs.isClosed.isOpen_compl⟩
  obtain ⟨A, hA, _, ⟨eU⟩⟩ := RiemannSphere.exists_punctured_plane hs hn
  obtain ⟨z, hz⟩ := hA.exists_notMem
  let a : U := eU.symm ⟨z, hz⟩
  let : SecondCountableTopology U := eU.secondCountableTopology
  obtain ⟨D⟩ := nonempty_planeCover_sphere hs hn a
  have hd' : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := hd
  have hdis : IsDiscrete (U : Set RiemannSphere)ᶜ := by
    change IsDiscrete (Sᶜ)ᶜ
    simpa using hs.isDiscrete
  obtain ⟨s, hs'⟩ := exists_section_parallelFiberClasses hp hd' hsurj D hb₁ hb₂ hdis c
  refine ⟨s, ?_⟩
  intro b hb
  let A := regularFiberAtlas e hp b (fun x hx ↦ hd x (hx.symm ▸ hb))
  let : ChartedSpace F ↥(p ⁻¹' {b}) := A.chartedSpace
  exact hs' ⟨b, hb⟩ A.contMDiff_val

end ComplexGeometry
