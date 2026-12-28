module

public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveConnected
public import ComplexGeometry.Fibration.VerticalDivisor.FibreDivisorSection
public import ComplexGeometry.LineBundle.Pullback.PullbackConstant

/-!
# Intersection with the Cartier divisor of an arbitrary compact fibre
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle Matrix

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T1Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections} (A : LineCocycle ℂ B κ)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem fibreDivisor_support :
    {x | (fibreDivisorSection hp b).val x = 0} = p ⁻¹' {b} :=
  Set.ext (fibreDivisorSection_zero_iff hp b)

theorem compact_fibreDivisorSection [PreconnectedSpace X] (hpr : IsProperMap p)
    (h : ∃ x, p x ≠ b) : IsCompactDivisor (fibreDivisorSection hp b) :=
  ⟨dense_fibreDivisorSection hp b h,by
    rw [fibreDivisor_support]
    exact hpr.isCompact_preimage isCompact_singleton⟩

namespace LineCocycle.IsCompactDivisor

variable [T2Space X] (d : finrank ℂ E = 2)

omit [T1Space B] [IsManifold 𝓘(ℂ) ∞ B] in
theorem degree_pullback_of_constant (D : IsCompactDivisor s)
    (h : ∀ x, s.val x = 0 → p x = b) : D.degree d (A.pullback hp) = 0 := by
  let := D.finite.fintype
  rw [D.degree_eq_sum]
  apply Finset.sum_eq_zero
  intro i _
  let Y := D.normalization i d
  have he : p ∘ Y.map = fun _ ↦ b :=
    funext fun y ↦ h _ (component_zero i (Y.mem y))
  have htr : ((A.pullback hp).pullback Y.holomorphic).IsTrivial := by
    rw [pullback_comp]
    exact (show ∀ (q : Y.Source → B) (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q),
        q = (fun _ ↦ b) → (A.pullback hq).IsTrivial from by
      rintro _ _ rfl
      exact A.isTrivial_pullback_const b) _ _ he
  exact mul_eq_zero_of_right _ htr.degree_eq_zero

variable (D : IsCompactDivisor (fibreDivisorSection hp b))

theorem component_degree_pullback (i : ↥(divisorComponents (fibreDivisorSection hp b))) :
    (D.componentDivisor i).degree d (A.pullback hp) = 0 := by
  apply (D.componentDivisor i).degree_pullback_of_constant hp b
  intro x hx
  exact (fibreDivisorSection_zero_iff hp b x).mp (component_zero i
    (((D.component i).isReduced_reducedSection.eq_zero_iff x).mp hx))

theorem component_degree_fibre (i : ↥(divisorComponents (fibreDivisorSection hp b))) :
    (D.componentDivisor i).degree d ((CurveDivisor.line (CurveDivisor.point b)).pullback hp) = 0 :=
  D.component_degree_pullback hp b _ d i

theorem degree_fibre_zero (A : LineCocycle ℂ B κ) : D.degree d (A.pullback hp) = 0 :=
  D.degree_pullback_of_constant hp b A d (fun x ↦ (fibreDivisorSection_zero_iff hp b x).mp)

theorem fibre_self_intersection :
    D.degree d ((CurveDivisor.line (CurveDivisor.point b)).pullback hp) = 0 :=
  D.degree_fibre_zero hp b d _

end LineCocycle.IsCompactDivisor

end ComplexGeometry
