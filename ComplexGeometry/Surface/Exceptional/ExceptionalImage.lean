module

public import ComplexGeometry.LineBundle.Canonical.JacobianAlong
public import ComplexGeometry.Surface.Exceptional.Basic

/-!
# Exceptional curves in the unramified locus
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  {p : X → Y}
  {i : RiemannSphere → X} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p)
  (hl : ∀ b, IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p (i b))
  (hinj : InjOn p (range i))

include hp hl hinj

omit [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ,E) ∞ Y] in
theorem IsEmbeddedRationalCurve.comp_of_unramified (C : IsEmbeddedRationalCurve E i) :
    IsEmbeddedRationalCurve E (p ∘ i) := by
  have hc := hp.comp C.holomorphic
  have hi : Injective (p ∘ i) := fun z w h ↦
    C.embedding.injective (hinj (mem_range_self z) (mem_range_self w) h)
  refine ⟨hc,(hc.continuous.isClosedEmbedding hi).isEmbedding,?_⟩
  intro x
  rw [mfderiv_comp x ((hp _).mdifferentiableAt (by simp))
    ((C.holomorphic _).mdifferentiableAt (by simp))]
  exact ((hl x).mfderivToContinuousLinearEquiv (by simp)).injective.comp (C.immersion x)

theorem IsExceptionalCurveOfFirstKind.comp_of_unramified [FiniteDimensional ℂ E]
    (hd : Module.finrank ℂ E = 2) (C : IsExceptionalCurveOfFirstKind E i) :
    IsExceptionalCurveOfFirstKind E (p ∘ i) := by
  have A := C.toIsEmbeddedRationalCurve.comp_of_unramified hp hl hinj
  refine ⟨A, (A.canonical_restriction_iff hd _).mpr ?_⟩
  rw [(jacobianIsoAlong hp C.holomorphic hl).picardClass_eq]
  exact (C.toIsEmbeddedRationalCurve.canonical_restriction_iff hd _).mp C.normal

end ComplexGeometry
