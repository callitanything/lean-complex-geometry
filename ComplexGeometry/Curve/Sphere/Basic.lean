module

public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Curve.Chart.CurveParameter

/-!
# The Riemann sphere as a complex curve

The two chart transitions are the identity and scalar inversion.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

theorem sphereManifold : IsManifold 𝓘(ℂ) ∞ RiemannSphere := by
  apply isManifold_of_contDiffOn 𝓘(ℂ) ∞ RiemannSphere
  intro e e' he he'
  suffices h : ContDiffOn ℂ ∞ (e.symm.trans e') (e.symm.trans e').source by
    simpa using h
  change e ∈ ({affine, atInfinity} : Set (OpenPartialHomeomorph RiemannSphere ℂ)) at he
  change e' ∈ ({affine, atInfinity} : Set (OpenPartialHomeomorph RiemannSphere ℂ)) at he'
  have hid (a : OpenPartialHomeomorph RiemannSphere ℂ) :
      ContDiffOn ℂ ∞ (a.symm.trans a) (a.symm.trans a).source := by
    apply contDiffOn_id.congr
    intro z hz
    exact a.right_inv hz.1
  simp only [mem_insert_iff, mem_singleton_iff] at he he'
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact hid affine
  · apply ((contDiffOn_inv ℂ : ContDiffOn ℂ ∞ (fun z : ℂ ↦ z⁻¹) {0}ᶜ).mono ?_).congr
    · intro z hz
      change atInfinity (affine.symm z) = z⁻¹
      simp
    · intro z hz
      have hh : affine.symm z ∈ atInfinity.source := hz.2
      simpa using hh
  · apply ((contDiffOn_inv ℂ : ContDiffOn ℂ ∞ (fun z : ℂ ↦ z⁻¹) {0}ᶜ).mono ?_).congr
    · intro z hz
      have hz0 : z ≠ 0 := by
        intro hz0
        subst z
        have hh : atInfinity.symm 0 ∈ affine.source := hz.2
        simp [atInfinity_symm, affine] at hh
      change affine (atInfinity.symm z) = z⁻¹
      rw [atInfinity_symm, reciprocal_coe hz0, affine_coe]
    · intro z hz hz0
      subst z
      have hh : atInfinity.symm 0 ∈ affine.source := hz.2
      simp [atInfinity_symm, affine] at hh
  · exact hid atInfinity

attribute [scoped instance] sphereManifold

theorem contMDiffAt_coe_iff {f : RiemannSphere → ℂ} {z : ℂ} :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f ↑z ↔ AnalyticAt ℂ (fun x : ℂ ↦ f ↑x) z := by
  simpa [Function.comp_def] using
    (analyticAt_symm_curveChart_iff (f := f) (↑z : RiemannSphere)
      (mem_chart_source ℂ (↑z : RiemannSphere))).symm

theorem contMDiffAt_infinity_iff {f : RiemannSphere → ℂ} :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f infinity ↔
      AnalyticAt ℂ (fun w : ℂ ↦ f (reciprocal ↑w)) 0 := by
  simpa [Function.comp_def, atInfinity_symm] using
    (analyticAt_symm_curveChart_iff (f := f) infinity
      (mem_chart_source ℂ infinity)).symm

theorem curveOrderAt_coe (f : RiemannSphere → ℂ) (z : ℂ) :
    curveOrderAt f ↑z = analyticOrderAt (fun x : ℂ ↦ f ↑x) z := by
  simp [curveOrderAt, Function.comp_def]

theorem curveOrderAt_infinity (f : RiemannSphere → ℂ) :
    curveOrderAt f infinity = analyticOrderAt (fun w : ℂ ↦ f (reciprocal ↑w)) 0 := by
  simp [curveOrderAt, Function.comp_def, atInfinity_symm]

end ComplexGeometry.RiemannSphere
