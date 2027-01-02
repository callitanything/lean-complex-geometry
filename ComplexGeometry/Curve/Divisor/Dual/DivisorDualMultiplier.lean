module

public import ComplexGeometry.Curve.Divisor.Dual.DivisorDualEquiv
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.MeromorphicMul
import ComplexGeometry.Fibration.Connected.CodiscreteFibers
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Precomposition on maps to the canonical line

In divisor coordinates precomposition becomes multiplication by the
same meromorphic function that acts covariantly on cohomology.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CurveDivisor

open CategoryTheory Opposite
open TauCeti.AlgebraicGeometry (WeilDivisor)
open TauCeti.RiemannSurface

open LineCocycle

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B] [ConnectedSpace B] (D E : Function.locallyFinsupp B ℤ)
  (f : MeromorphicFunction B)
  (hf : ∀ x, (((-toWeil E) x - (-toWeil D) x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x f)

variable {ι κ : Type*} {L : LineCocycle ℂ B ι} {K : LineCocycle ℂ B κ}
  (e : (line D).Iso L) (i : (line E).Iso K) (b : L.Hom K)

theorem differentialSectionsEquivHomOfIso_naturality
    (hb : ∀ x, f.finitePart =ᶠ[𝓝[≠] x] (i.symm.hom.comp (b.comp e.hom)).val)
    (η : differentialSections (-toWeil E) ⊤) :
    differentialSectionsEquivHomOfIso D e (differentialSections.meromorphicMul f hf η) =
      (differentialSectionsEquivHomOfIso E i η).comp b := by
  let s := differentialSectionsEquivHomOfIso D e (differentialSections.meromorphicMul f hf η)
  let t := (differentialSectionsEquivHomOfIso E i η).comp b
  have hnear (x : B) : ∀ᶠ y in 𝓝[≠] x, s.val y = t.val y := by
    filter_upwards [(toWeil D).eventually_eq_zero_nhdsNE x,
      (toWeil E).eventually_eq_zero_nhdsNE x, hb x,
      differentialSections.toOneForm_meromorphicMul_eventuallyEq f hf η x] with y hyD hyE hyf hyform
    have hD : D y = 0 := by simpa using hyD
    have hE : E y = 0 := by simpa using hyE
    have hc : oneFormCoefficients B (differentialSections.toOneForm (-toWeil D)
        (differentialSections.meromorphicMul f hf η)) y =
        f.finitePart y * oneFormCoefficients B (differentialSections.toOneForm (-toWeil E) η) y := by
      rw [oneFormCoefficients_apply, oneFormCoefficients_apply]
      apply (OneForm.coeff_eq_iff _ (chart_mem_maximalAtlas y) (mem_chart_source ℂ y)).mpr
      rw [mul_smul, (OneForm.coeff_eq_iff _ (chart_mem_maximalAtlas y)
        (mem_chart_source ℂ y)).mp rfl, hyform]
      rfl
    change (differentialSectionsEquivHomOfIso D e
      (differentialSections.meromorphicMul f hf η)).val y =
      ((differentialSectionsEquivHomOfIso E i η).comp b).val y
    rw [differentialSectionsEquivHomOfIso_apply D e _ hD, Hom.comp_apply,
      differentialSectionsEquivHomOfIso_apply E i η hE, hc, hyf]
    simp only [Hom.comp_apply, Iso.symm_hom_apply]
    have he := e.ne_zero y
    have hi := i.ne_zero y
    field_simp
  apply (L.homLine (canonicalLine ℂ B)).eq_of_dense
    (U := {y | s.val y = t.val y})
  · intro x
    apply mem_closure_iff_frequently.mpr
    let : (𝓝[≠] x).NeBot := nhdsNE_neBot_curve x
    exact (hnear x).frequently.filter_mono nhdsWithin_le_nhds
  · intro y hy
    exact hy

end ComplexGeometry.CurveDivisor
