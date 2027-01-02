module

import ComplexGeometry.Surface.OneForm.Divisor.Enlargement
import ComplexGeometry.LineBundle.Section.Tangent.ZeroSet
import ComplexGeometry.Surface.Divisor.Component.AnalyticSubset
import ComplexGeometry.Surface.OneForm.Divisor.Maximal
public import ComplexGeometry.Algebra.AlternatingForm.SurfaceVector
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
public import ComplexGeometry.Surface.OneForm.Divisor.Divisibility
import ComplexGeometry.Surface.OneForm.Divisor.TangentMap

/-!
# The tangent map of a one-form with the divisorial zeros removed
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.holomorphicOneForms

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type} {D : LineCocycle E X ι} {s : D.sections}
  {α β : holomorphicOneForms E X}
  (e : E ≃ₗ[ℂ] ℂ × ℂ)
  [T2Space X] {b : Basis (Fin 2) ℂ E}

/-- Contract a one-form after removing all divisorial zeros. It suffices
that one wedge admits a compact divisor with dense nonvanishing locus. -/
theorem exists_saturated_map (d : finrank ℂ E = 2) (T : IsCompactDivisor (L := (canonicalLine E X).power 1) (wedge b α β)) :
    ∃ (ι : Type) (D : LineCocycle E X ι) (s : D.sections), Dense {x | s.val x ≠ 0} ∧
      DividesForm s α ∧
      let L := ((canonicalLine E X).power (-1 : ℤ)).tensor D
      ∃ V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y, (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
        {x | V x = 0}.Finite ∧ ∀ x : X, s.val x • (V x : E) = surfaceVector e (α.val x).toLinearMap := by
  obtain ⟨ι,D,s,hs,h,hm⟩ := exists_maximal_dividesForm T
  obtain ⟨V,hV,hv⟩ := h.exists_tangent_map e hs
  let L := ((canonicalLine E X).power (-1 : ℤ)).tensor D
  refine ⟨ι,D,s,hs,h,V,hV,?_,hv⟩
  have ha := L.isAnalyticSubset_tangent_map (V := V) hV
  apply T.finite_analytic_subset d ha
  · intro x hx
    have hvx := (hv x).symm
    change V x = 0 at hx
    rw [hx] at hvx
    have hα : α.val x = 0 := by
      have h₀ : (α.val x).toLinearMap = 0 :=
        (surfaceVector e).map_eq_zero_iff.mp (hvx.trans (smul_zero _))
      ext v
      exact LinearMap.congr_fun h₀ v
    change (wedge b α β).val x = 0
    rw [wedge_apply,hα]
    simp
  · intro C hC
    exact hm C (dividesForm_tensor_of_vanishing e hV hv (T.equations.reduced C)
      (fun _ hx ↦ hC hx))

end ComplexGeometry.holomorphicOneForms
