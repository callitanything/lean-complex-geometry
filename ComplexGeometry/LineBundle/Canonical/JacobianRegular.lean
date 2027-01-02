module

public import ComplexGeometry.LineBundle.Canonical.Jacobian
import ComplexGeometry.Manifold.Derivative.LocalInverseCharts
import ComplexGeometry.AnalyticSet.Regular.RegularDensity
public import ComplexGeometry.Manifold.Chart.ChartDifferential

/-!
# The determinant section and the locus of local biholomorphisms
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  {f : X → Y} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ f)

theorem jacobianHom_eq_det (x : X) :
    (jacobianHom hf).val x = (modelDifferential E E f x).det := by
  change mapJacobian E f x (f x) x = _
  rw [modelDifferential,((hf x).mdifferentiableAt (by simp)).mfderiv_abuse]
  simp only [modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  rfl

theorem jacobianHom_ne_zero_iff (x : X) :
    (jacobianHom hf).val x ≠ 0 ↔ IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ f x := by
  constructor
  · rw [jacobianHom_eq_det,ne_eq,LinearMap.det_eq_zero_iff_ker_ne_bot,not_ne_iff,
      LinearMap.ker_eq_bot]
    exact isLocalDiffeomorphAt_of_injective_mfderiv (Eventually.of_forall hf)
  exact fun h ↦ mapJacobian_ne_zero h (mem_chart_source E x) (mem_chart_source E (f x))

theorem jacobianHom_ne_zero_of_surjective [T2Space Y] [Nonempty Y]
    (hp : IsProperMap f) (hs : Surjective f) : jacobianHom hf ≠ 0 := by
  obtain ⟨y,hy⟩ := (dense_regularValueLocus hf hp).nonempty
  obtain ⟨x,hx⟩ := hs y
  have hm : Surjective (modelDifferential E E f x) := (mem_regularValueLocus hf hp y).mp hy x hx
  have hn : (jacobianHom hf).val x ≠ 0 := by
    rw [jacobianHom_eq_det,ne_eq,LinearMap.det_eq_zero_iff_ker_ne_bot,not_ne_iff,
      LinearMap.ker_eq_bot,LinearMap.injective_iff_surjective]
    exact hm
  exact fun he ↦ hn (he ▸ rfl)

end ComplexGeometry
