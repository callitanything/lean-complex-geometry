module

public import ComplexGeometry.Divisor.NormalBundle.NormalProjection
public import ComplexGeometry.Fibration.RegularFiber.Basic
import ComplexGeometry.Fibration.RegularFiber.FiberDifferential

/-!
# The normal projection along a regular fiber over a curve

The differential takes values in a single tangent line of the base. The
preferred coordinates there trivialize the quotient along the whole fiber.
-/

@[expose] public noncomputable section

open Function Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E F X M B : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace F X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  (e : E ≃ₗ[ℂ] F × ℂ) {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)

/-- A regular level of the ambient map trivializes the normal line of
a codimension-one immersion contained in it. -/
def fiberNormalProjection {i : X → M} (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
    {b : B} (hc : ∀ x, p (i x) = b)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x))
    (hsur : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p (i x))) :
    NormalProjection E i (LineCocycle.trivial F X) where
  project x := modelDifferential E ℂ p (i x)
  surjective := hsur
  ker x := by
    let u := modelDifferential F E i x
    let v := modelDifferential E ℂ p (i x)
    change v.ker = u.range
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact LinearMap.range_le_ker_iff.mpr (modelDifferential_comp_of_constant hi hp hc x)
    · have hd := v.finrank_range_add_finrank_ker
      have hs : Surjective v := hsur x
      have hu : Injective u := hinj x
      rw [LinearMap.range_eq_top.mpr hs, finrank_top, e.finrank_eq, finrank_prod] at hd
      rw [LinearMap.finrank_range_of_inj hu]
      omega
  regular a v := by
    apply ((contMDiffAt_chartDifferential hp.contMDiffAt (a := i a) v).comp a
      hi.contMDiffAt).congr_of_eventuallyEq
    filter_upwards [hi.continuous.continuousAt.eventually
      ((chartAt E (i a)).open_source.mem_nhds (mem_chart_source E (i a)))] with x hx
    simp only [Function.comp_apply, chartDifferential_along_fiber hc hx,
      normalChart, LineCocycle.trivial, one_smul]
    rfl

/-- The normal projection on the level set itself. -/
def regularFiberNormalProjection (b : B)
    (hy : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    let A := regularFiberAtlas e hp b hy
    letI := A.chartedSpace
    NormalProjection E (Subtype.val : ↥(p ⁻¹' {b}) → M)
      (LineCocycle.trivial F ↥(p ⁻¹' {b})) :=
  let A := regularFiberAtlas e hp b hy
  letI := A.chartedSpace
  fiberNormalProjection e hp A.contMDiff_val (b := b) (fun x ↦ x.property)
    A.injective_mfderiv_val (fun x ↦ hy x.val x.property)

end ComplexGeometry
