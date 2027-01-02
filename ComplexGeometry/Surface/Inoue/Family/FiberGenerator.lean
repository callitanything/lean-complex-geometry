module

import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormBetti
import ComplexGeometry.Surface.Inoue.Period.SmoothPeriods
import ComplexGeometry.Surface.Inoue.Period.RegularPeriod
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Manifold.OneForm.Cohomology.ClosedOneForm
public import ComplexGeometry.Surface.Inoue.Basic
import ComplexGeometry.Manifold.OneForm.Cohomology.FirstDeRhamMap
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction

/-!
# A simultaneous generator on the regular fibers

One global closed form generates the first real de Rham cohomology of
each regular Inoue fiber. The scalar may depend on the chosen fiber and
the chosen form on that fiber.
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

universe u

variable {E F : Type*} {M B : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [FiniteDimensional ℂ F] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ) ∞ B] {π : M → B}
  (e : E ≃ₗ[ℂ] F × ℂ) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ π)
  (hc : IsClosedMap π)
  (h : ∀ b (hb : ∀ x, π x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) π x)),
    letI := (regularFiberAtlas e hp b hb).chartedSpace; IsInoueSurface F (π ⁻¹' {b}))

include hc h

variable [T2Space M] [T2Space B] [ConnectedSpace M] [SigmaCompactSpace M]

theorem exists_fiber_generator_of_inoue_regularFibers :
    ∃ β : RealOneForm E M, β.Closed ∧
      ∀ b (hb : ∀ x, π x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) π x)),
        letI := (regularFiberAtlas e hp b hb).chartedSpace
        let α := β.pullback F (Subtype.val : ↥(π ⁻¹' {b}) → M)
        α.Closed ∧ ¬ α.Exact ∧
          ∀ η : RealOneForm F ↥(π ⁻¹' {b}), η.Closed → ∃! c : ℝ, (η - c • α).Exact := by
  let : Nonempty B := Nonempty.map π inferInstance
  obtain ⟨V,hV,hd,hn,hb⟩ := exists_inoue_open_of_regular e hp hc h
  obtain ⟨_,β,_,hβ,_,hpos⟩ := hV.exists_closed_form_of_inoue hd hn
  refine ⟨β,hβ,fun b he ↦ ?_⟩
  let A := regularFiberAtlas e hp b he
  let := A.chartedSpace
  let := A.isManifold
  let := (h b he).surface.connected
  let := isManifold_real E M
  let := isManifold_real F (π ⁻¹' {b})
  have hc' := hβ.pullback (contMDiff_real A.contMDiff_val)
  have hx := hpos b ((hb b).mpr he)
  exact ⟨hc',hx,fun _ hη ↦ hc'.existsUnique_smul_of_firstBettiNumber_le_one hx
    (h b he).firstBettiNumber_eq_one.le hη⟩

end ComplexGeometry
