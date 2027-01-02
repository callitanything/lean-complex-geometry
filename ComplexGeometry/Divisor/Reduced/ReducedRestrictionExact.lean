module

public import ComplexGeometry.Divisor.Reduced.ReducedRestriction
public import ComplexGeometry.Divisor.Structure.DivisorStalk
public import ComplexGeometry.Fibration.DirectImage.Frame.DirectStalkCoefficients
import ComplexGeometry.Divisor.Reduced.ReducedGermKernel
import ComplexGeometry.Sheaf.Stalk.StalkExact

/-!
# The exact sequence comparing a reduced divisor and a finite parametrization
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M} {b : B} {x : M}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)

open holomorphicGerms

namespace LineCocycle

variable {ι κ : Type*} {L : LineCocycle E M ι} {s : L.sections}
  (K : LineCocycle E M κ)

namespace IsReducedSection

variable (hr : L.IsReducedSection s (range i))
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ B]
variable [T2Space B] (hc : IsClosedMap i) (hf : ∀ y, (i ⁻¹' {y}).Finite)

theorem divisorPullback_divisorGerm (u : holomorphicGerms E x) :
    K.directStalkCoeffEquiv hi hc (hf x)
      (moduleStalkMap x (hr.divisorPullback hi K) (divisorGerm s K x u)) =
      fiberPullback hi x u := by
  let v := (K.stalkEquiv x).symm u
  change K.directStalkCoeffEquiv hi hc (hf x)
    (moduleStalkMap x _ (moduleStalkMap x (divisorProjection s K) v)) = _
  rw [← moduleStalkMap_comp,divisorProjection_comp_divisorPullback,
    directStalkCoeffEquiv_pullbackUnit]
  exact congrArg (fiberPullback hi x) ((K.stalkEquiv x).apply_symm_apply u)

include hc hf in
theorem mono_divisorPullback : Mono (hr.divisorPullback hi K) := by
  apply mono_of_injective_moduleStalkMap
  intro y
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨u,rfl⟩ := surjective_divisorGerm s K y v
  rw [divisorGerm_eq_zero_iff,← hr.fiberPullback_eq_zero_iff hi hc,
    ← hr.divisorPullback_divisorGerm hi K hc hf,hv,map_zero]

include hc hf in
theorem shortExact_pullbackSequence : (hr.pullbackSequence hi K).ShortExact :=
  ShortComplex.ShortExact.mk' (hr.exact_pullbackSequence hi K)
    (hr.mono_divisorPullback hi K hc hf)
    (inferInstanceAs (Epi (cokernel.π (K.pullbackUnit hi))))

end IsReducedSection

end LineCocycle

end ComplexGeometry
