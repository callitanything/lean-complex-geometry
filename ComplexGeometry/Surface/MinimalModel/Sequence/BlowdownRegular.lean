module

public import ComplexGeometry.Surface.MinimalModel.Sequence.PointBlowdown
import ComplexGeometry.Surface.Blowup.Canonical.Jacobian
import ComplexGeometry.Surface.Blowup.Canonical.Modification
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A point blow-down is a local biholomorphism exactly on singleton fibers
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

open PointBlowup

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  {p : X → Y}

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem IsPointBlowdown.isLocalDiffeomorphAt_iff (hp : IsPointBlowdown E p) (x : X) :
    IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p x ↔ ∀ y, p y = p x → y = x := by
  obtain ⟨e,a,φ,hφ⟩ := hp
  let := e.symm.toLinearEquiv.finiteDimensional
  have hb : p ∘ φ.symm = blowdown e a := by
    funext u
    rw [comp_apply,← hφ,φ.apply_symm_apply]
  constructor
  · intro h y hy
    have hx : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p (φ.symm (φ x)) := by
      rw [φ.symm_apply_apply]
      exact h
    have ht := (φ.symm.isLocalDiffeomorph (φ x)).comp _ _ hx
    rw [hb] at ht
    rw [← hφ,← hφ,blowdown_eq_iff] at hy
    rcases hy with he | ⟨_,hxe⟩
    · exact φ.injective he
    exact (mapJacobian_ne_zero ht (mem_chart_source E _) (mem_chart_source E _)
      ((jacobianHom_zero_iff e a _).mpr hxe)).elim
  · intro h
    have hn : (φ x).base ≠ a := by
      intro hxa
      have he (b : RiemannSphere) : φ.symm (exceptional e a b) = x := by
        apply h
        rw [← hφ,φ.apply_symm_apply,← hφ x]
        exact hxa.symm
      obtain ⟨z,w,hne⟩ := exists_pair_ne RiemannSphere
      exact hne (injective_exceptional e a (φ.symm.injective ((he z).trans (he w).symm)))
    rw [← show blowdown e a ∘ φ = p from funext hφ]
    exact (φ.isLocalDiffeomorph x).comp _ _ (isLocalDiffeomorphAt_blowdown e a hn)

end ComplexGeometry
