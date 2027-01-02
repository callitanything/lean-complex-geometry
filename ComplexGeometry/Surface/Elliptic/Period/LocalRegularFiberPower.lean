module
import ComplexGeometry.Surface.Elliptic.Period.LocalFiberPower
import ComplexGeometry.Surface.Elliptic.Equality.SmoothSupportPrimitive
import ComplexGeometry.Manifold.Product.ProductDifferential
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity

/-! # A regular local power coordinate for a smooth primitive fiber -/

public noncomputable section
open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open LineCocycle CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [PreconnectedSpace X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [Nontrivial B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p) (b : B)
  {x : X} (hx : p x = b)

include hx in
/-- Over a smooth connected fiber support, the local power coordinate has surjective differential. -/
theorem primitiveFiber_local_regular_power (epair : E ≃ₗ[ℂ] ℂ × ℂ)
    (hconn : IsConnected (p ⁻¹' {b}))
    (hrg : hypersurfaceRegularLocus E (p ⁻¹' {b}) = p ⁻¹' {b}) :
    ∃ g : X → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x ∧ g x = 0 ∧ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) g x) ∧
      (¬ ∀ᶠ y in 𝓝 x, g y = 0) ∧ ∀ᶠ y in 𝓝 x, curveParameter b (p y) = g y ^ fiberMultiplicity hp hs b := by
  let L := primitiveFiberLine hp hs b
  let v := primitiveFiberSection hp hs b
  obtain ⟨g,r,hg,hg0,hnon,hpow,hr,hr0,hgr⟩ := primitiveFiber_local_power_coeff hp hs b hx
  have hi : x ∈ L.domain (L.indexAt x) := L.mem_domain x
  have hdef := isDefiningSection_primitiveFiber_of_regularLocus hp hs b hconn hrg epair
  have hreg := hdef.equation hi
  have hcz : L.coeff v.val (L.indexAt x) x = 0 := hreg.zero_iff.mpr (by simpa using hx)
  have hsurj : Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) g x) := by
    change Surjective (modelDifferential E ℂ g x)
    have hcSurj : Surjective (modelDifferential E ℂ (L.coeff v.val (L.indexAt x)) x) := hreg.surjective hcz
    intro z
    obtain ⟨w,hw⟩ := hcSurj (z / r x)
    refine ⟨w,?_⟩
    rw [hgr, modelDifferential_mul hr hreg.regular, hcz, zero_mul, add_zero, hw]
    exact mul_div_cancel₀ z hr0
  exact ⟨g,hg,hg0,hsurj,hnon,hpow⟩
end ComplexGeometry
