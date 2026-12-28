module

public import ComplexGeometry.LineBundle.Root.Presentation.Basic
public import ComplexGeometry.Divisor.Arc.ArcOrder
public import ComplexGeometry.LineBundle.Sheaf.Module

/-!
# A root presentation computes the transverse multiplicity
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {f : M → ℂ} (D : RootPresentation E f)

include D in
theorem contMDiff : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f := by
  have hh := (D.line.power D.multiplicity).contMDiff_div D.frame D.nonzero
    (D.line.powSection D.sectionOf D.multiplicity)
  have he : (fun x ↦ (D.line.powSection D.sectionOf D.multiplicity).val x / D.frame.val x) = f := by
    funext x
    simpa only [LineCocycle.powSection_apply] using D.equation x
  rw [he] at hh
  exact hh

theorem order_transverse [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    (hd : D.IsReduced) {c : ℂ → M} (hc : IsTransverseArc E (f ⁻¹' {0}) c) :
    curveOrderAt (f ∘ c) 0 = D.multiplicity := by
  have hv : D.line.orderAlong D.sectionOf c = 1 :=
    ((show D.line.IsReducedSection D.sectionOf (f ⁻¹' {0}) from hd).orderAlong_eq_one_iff hc.1).2 hc
  have hw : (D.line.power D.multiplicity).orderAlong D.frame c = 0 :=
    ((D.line.power D.multiplicity).orderAlong_eq_zero hc.1).2 (D.nonzero (c 0))
  have hpow := D.line.orderAlong_powSection D.sectionOf D.multiplicity hc.1
  rw [hv, mul_one] at hpow
  have hf := D.contMDiff.contMDiffAt.comp 0 hc.1
  have hs := (((D.line.power D.multiplicity).mem_sections_iff_at_index.mp D.frame.property)
    (c 0)).comp 0 hc.1
  have he : (((D.line.power D.multiplicity).coeff
      (D.line.powSection D.sectionOf D.multiplicity).val
      ((D.line.power D.multiplicity).indexAt (c 0))) ∘ c) =
      (fun z ↦ (f ∘ c) z * (((D.line.power D.multiplicity).coeff D.frame.val
        ((D.line.power D.multiplicity).indexAt (c 0))) ∘ c) z) := by
    funext z
    have heq := (div_eq_iff (D.nonzero (c z))).mp (D.equation (c z))
    simp only [Function.comp_apply, LineCocycle.coeff, LineCocycle.powSection_apply]
    rw [heq]
    ring
  change curveOrderAt _ 0 = _ at hpow hw
  rw [he, curveOrderAt_mul hf hs, hw, add_zero] at hpow
  exact hpow

end RootPresentation

end ComplexGeometry
