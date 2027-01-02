module

public import ComplexGeometry.LineBundle.Section.Differential.Bracket
import ComplexGeometry.Manifold.Product.ProductDifferential

/-!
# The alternating differential in fixed coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι}
variable [IsManifold 𝓘(ℂ,E) ∞ X] (s t : L.sections)

/-- Express the two sections in one frame and differentiate with respect
to the chart at its chosen center. -/
def chartBracket (a x : X) : E →ₗ[ℂ] ℂ :=
  L.coeff s.val (L.indexAt a) x • chartDifferential E ℂ (L.coeff t.val (L.indexAt a)) a x -
    L.coeff t.val (L.indexAt a) x • chartDifferential E ℂ (L.coeff s.val (L.indexAt a)) a x

theorem chartBracket_eq {a x : X} (hx : x ∈ (chartAt E a).source)
    (hi : x ∈ L.domain (L.indexAt a)) :
    chartBracket s t a x =
      L.factor (L.indexAt x) (L.indexAt a) x ^ 2 •
        (sectionBracket s t x).comp (preferredToChart hx).symm.toLinearMap := by
  ext v
  have he := DFunLike.congr_fun (sectionBracket_change s t hi) ((preferredToChart hx).symm v)
  simp only [chartBracket,LinearMap.sub_apply,LinearMap.smul_apply,chartDifferential_scalar hx]
  exact he

theorem contMDiffAt_chartBracket (a : X) (v : E) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun x ↦ chartBracket s t a x v) a := by
  have hs := L.mem_sections_iff_at_index.mp s.property a
  have ht := L.mem_sections_iff_at_index.mp t.property a
  exact (hs.mul (contMDiffAt_chartDifferential ht v)).sub
    (ht.mul (contMDiffAt_chartDifferential hs v))

end ComplexGeometry.LineCocycle
