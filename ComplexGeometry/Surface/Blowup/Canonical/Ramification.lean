module

import ComplexGeometry.Surface.Blowup.Canonical.Jacobian
import ComplexGeometry.Manifold.Derivative.LocalInverse
public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.LineBundle.Canonical.Jacobian
public import ComplexGeometry.Surface.Blowup.Canonical.Determinant
public import ComplexGeometry.Surface.Blowup.PointBlowupManifold

/-!
# The ramification divisor of a blow-down is reduced
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
variable [T2Space X] [IsManifold 𝓘(ℂ, E) ∞ X]
variable [FiniteDimensional ℂ E]

open LineCocycle

theorem jacobianHom_coeff_near (q : RiemannSphere) :
    let p := exceptional e a q
    let L := ((canonicalLine E X).pullback (contMDiff_blowdown e a)).homLine
      (canonicalLine E (PointBlowup e a))
    L.coeff (jacobianHom (contMDiff_blowdown e a)).val (a,p) =ᶠ[𝓝 p]
      ((signedAxis (index q)).comp e.toContinuousLinearMap) ∘ chartAt E p := by
  intro p L
  filter_upwards [(chartAt E p).open_source.mem_nhds (mem_chart_source E p),
    (continuous_blowdown e a).continuousAt.preimage_mem_nhds
      ((chartAt E a).open_source.mem_nhds (show blowdown e a p ∈ _ from mem_chart_source E a))]
    with x hx hy
  exact (jacobianHom_coeff (contMDiff_blowdown e a) hx hy).trans
    (mapJacobian_exceptional e a hx)

theorem surjective_jacobianHom (q : RiemannSphere) :
    Surjective (sectionDifferential (jacobianHom (contMDiff_blowdown e a))
      (exceptional e a q)) := by
  let p := exceptional e a q
  let ℓ := (signedAxis (index q)).comp e.toContinuousLinearMap
  let L := ((canonicalLine E X).pullback (contMDiff_blowdown e a)).homLine
    (canonicalLine E (PointBlowup e a))
  change Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ)
    (L.coeff (jacobianHom (contMDiff_blowdown e a)).val (a,p)) p)
  have ht := isLocalDiffeomorphAt_chartAt (mem_chart_source E p)
  have hℓ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ ℓ := ℓ.contDiff.contMDiff
  rw [(jacobianHom_coeff_near e a q).mfderiv_eq]
  change Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) (ℓ ∘ chartAt E p) p)
  rw [mfderiv_comp p ((hℓ _).mdifferentiableAt (by simp))
    (ht.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, ℓ.fderiv]
  have he : Surjective ℓ := (surjective_signedAxis (index q)).comp e.surjective
  exact he.comp (ht.mfderivToContinuousLinearEquiv (by simp)).surjective

theorem isDefiningSection_jacobianHom :
    IsDefiningSection (jacobianHom (contMDiff_blowdown e a)) (range (exceptional e a)) := by
  refine ⟨jacobianHom_zero_iff e a, fun x hx ↦ ?_⟩
  obtain ⟨q,rfl⟩ := (jacobianHom_zero_iff e a x).mp hx
  exact surjective_jacobianHom e a q

end PointBlowup

end ComplexGeometry
