module

public import ComplexGeometry.Sheaf.Duality.TopPairing
import ComplexGeometry.Sheaf.Duality.IntegralDegree
public import ComplexGeometry.Sheaf.Dolbeault.BundleComparison
public import ComplexGeometry.Sheaf.Module.Hom.Frame
import ComplexGeometry.Manifold.Hermitian.DolbeaultCoordinates

/-!
# Evaluation of bundle-valued Dolbeault representatives

On a compact Hausdorff complex manifold, closed forms with values in a locally
framed module and in the dual of its recovered bundle evaluate by integration.
The form with values in the bundle comes first. The dual-bundle closed forms, classes, and evaluation integral allow the model
to lie in any universe. The comparisons with the sheaf of holomorphic forms and
the top-form trace use model and manifold in `Type`.
-/

public noncomputable section

open ComplexGeometry ComplexGeometry.ANNSComparison TopologicalSpace HolomorphicModule
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open ANNS.NonnegativeCohomology ComplexGeometry.FormComparison
open scoped Manifold ContDiff

namespace ComplexGeometry.SerreDuality

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
variable {r : ℕ} (hf : HasLocalFrames N r)

/-- Closed forms with values in the dual of the bundle recovered from `N`. -/
abbrev dualBundleDolbeaultCycles (p q : ℕ) :=
  closedDolbeaultForms (Dual.bundle (framedBundle E M (modelCoordinates E) N hf).data).data p q

/-- Dolbeault classes with values in the dual of the bundle recovered from `N`. -/
abbrev dualBundleDolbeaultCohomology (p q : ℕ) :=
  Dolbeault.Dol (Dual.bundle (framedBundle E M (modelCoordinates E) N hf).data).data p q

/-- Exact dual-bundle-valued forms, as a subspace of the closed forms. -/
abbrev dualBundleDolbeaultBoundaries (p q : ℕ) :
    Submodule ℂ (dualBundleDolbeaultCycles E M N hf p q) :=
  boundaries ((Dual.bundle (framedBundle E M (modelCoordinates E) N hf).data).data.dbar ⊤ p)
    (fun _ v ↦ (Dual.bundle (framedBundle E M (modelCoordinates E) N hf).data).data.dbar_square v) q

/-- The Dolbeault class of a closed dual-bundle-valued form. -/
abbrev dualBundleDolbeaultClass (p q : ℕ) : dualBundleDolbeaultCycles E M N hf p q →ₗ[ℂ]
    dualBundleDolbeaultCohomology E M N hf p q := dolbeaultClass

/-- There are no nonzero exact forms in antiholomorphic degree zero. -/
theorem dualBundleDolbeaultBoundaries_zero (p : ℕ) :
    dualBundleDolbeaultBoundaries E M N hf p 0 = ⊥ := rfl

/-- A dual-bundle-valued closed form has zero class exactly when it is exact. -/
theorem dualBundleDolbeaultClass_eq_zero_iff (p q : ℕ)
    (w : dualBundleDolbeaultCycles E M N hf p q) :
    dualBundleDolbeaultClass E M N hf p q w = 0 ↔
      w ∈ dualBundleDolbeaultBoundaries E M N hf p q := by
  change (dualBundleDolbeaultBoundaries E M N hf p q).mkQ w = 0 ↔ _
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]

/-- Every dual-bundle Dolbeault class has a closed representative. -/
theorem dualBundleDolbeaultClass_surjective (p q : ℕ) :
    Function.Surjective (dualBundleDolbeaultClass E M N hf p q) :=
  (dualBundleDolbeaultBoundaries E M N hf p q).mkQ_surjective

variable [T2Space M] [CompactSpace M]

/-- The integral of the evaluation product of closed forms. The bundle-valued
form comes first. The top component is integrated, so the value is zero when
`q + l` differs from the complex dimension. -/
def bundleSerreIntegral {q l : ℕ} (v : bundleDolbeaultCycles E M N hf 0 q)
    (w : dualBundleDolbeaultCycles E M N hf (Module.finrank ℂ E) l) : ℂ :=
  serreFormIntegral (Tangent.Hermitian.choose (pure E M (modelCoordinates E))) v w

/-- The evaluation integral is computed using any metric in the fixed display. -/
theorem bundleSerreIntegral_eq (g : Fundamental.Metric (pure E M (modelCoordinates E)))
    {q l : ℕ} (v : bundleDolbeaultCycles E M N hf 0 q)
    (w : dualBundleDolbeaultCycles E M N hf (Module.finrank ℂ E) l) :
    bundleSerreIntegral E M N hf v w = serreFormIntegral g v w :=
  serreFormIntegral_independent _ g v w

/-- The evaluation integral vanishes when the antiholomorphic degrees do not
add to the complex dimension. -/
theorem bundleSerreIntegral_eq_zero {q l : ℕ} (hne : q + l ≠ Module.finrank ℂ E)
    (v : bundleDolbeaultCycles E M N hf 0 q)
    (w : dualBundleDolbeaultCycles E M N hf (Module.finrank ℂ E) l) :
    bundleSerreIntegral E M N hf v w = 0 :=
  serreFormIntegral_eq_zero E M N hf (modelCoordinates E)
    (Tangent.Hermitian.choose (pure E M (modelCoordinates E))) hne v w

private theorem bundleSerreIntegral_eq_of_classes_of_complementary {q l : ℕ} (h : q + l = Module.finrank ℂ E)
    (v v' : bundleDolbeaultCycles E M N hf 0 q)
    (w w' : dualBundleDolbeaultCycles E M N hf (Module.finrank ℂ E) l)
    (hv : bundleDolbeaultClass E M N hf 0 q v = bundleDolbeaultClass E M N hf 0 q v')
    (hw : dualBundleDolbeaultClass E M N hf (Module.finrank ℂ E) l w =
      dualBundleDolbeaultClass E M N hf (Module.finrank ℂ E) l w') :
    bundleSerreIntegral E M N hf v w = bundleSerreIntegral E M N hf v' w' := by
  let g := Tangent.Hermitian.choose (pure E M (modelCoordinates E))
  calc
    bundleSerreIntegral E M N hf v w = serrePairing E M (modelCoordinates E) N hf h
        (dolbeaultEquiv E M (modelCoordinates E) N hf q (dolbeaultClass v))
        (dualDolbeaultEquiv E M (modelCoordinates E) N hf l (dolbeaultClass w)) :=
      (serrePairing_integral E M (modelCoordinates E) N hf g h v w).symm
    _ = serrePairing E M (modelCoordinates E) N hf h
        (dolbeaultEquiv E M (modelCoordinates E) N hf q (dolbeaultClass v'))
        (dualDolbeaultEquiv E M (modelCoordinates E) N hf l (dolbeaultClass w')) := by
      change serrePairing E M (modelCoordinates E) N hf h
        (dolbeaultEquiv E M (modelCoordinates E) N hf q (bundleDolbeaultClass E M N hf 0 q v))
        (dualDolbeaultEquiv E M (modelCoordinates E) N hf l
          (dualBundleDolbeaultClass E M N hf (Module.finrank ℂ E) l w)) = _
      rw [hv, hw]
      rfl
    _ = bundleSerreIntegral E M N hf v' w' :=
      serrePairing_integral E M (modelCoordinates E) N hf g h v' w'

/-- The evaluation integral depends only on the two Dolbeault classes. -/
theorem bundleSerreIntegral_eq_of_classes {q l : ℕ}
    (v v' : bundleDolbeaultCycles E M N hf 0 q)
    (w w' : dualBundleDolbeaultCycles E M N hf (Module.finrank ℂ E) l)
    (hv : bundleDolbeaultClass E M N hf 0 q v = bundleDolbeaultClass E M N hf 0 q v')
    (hw : dualBundleDolbeaultClass E M N hf (Module.finrank ℂ E) l w =
      dualBundleDolbeaultClass E M N hf (Module.finrank ℂ E) l w') :
    bundleSerreIntegral E M N hf v w = bundleSerreIntegral E M N hf v' w' := by
  by_cases h : q + l = Module.finrank ℂ E
  · exact bundleSerreIntegral_eq_of_classes_of_complementary E M N hf h v v' w w' hv hw
  · rw [bundleSerreIntegral_eq_zero E M N hf h, bundleSerreIntegral_eq_zero E M N hf h]

private theorem bundleSerreIntegral_eq_trace_coordinates {q l : ℕ}
    (h : q + l = Module.finrank ℂ E)
    (v : bundleDolbeaultCycles E M N hf 0 q)
    (w : dualBundleDolbeaultCycles E M N hf (Module.finrank ℂ E) l) :
    bundleSerreIntegral E M N hf v w = canonicalTrace E M (modelCoordinates E)
      (canonicalDolbeaultEquiv E M (modelCoordinates E) (Module.finrank ℂ E)
        (dolbeaultClass (FormSheaf.wedgeCycle
          (Partners.evaluation (framedBundle E M (modelCoordinates E) N hf).data) v w h))) :=
  (serrePairing_integral E M (modelCoordinates E) N hf
    (Tangent.Hermitian.choose (pure E M (modelCoordinates E))) h v w).symm.trans
      (serrePairing_eq_trace E M (modelCoordinates E) N hf h v w)

end ComplexGeometry.SerreDuality

namespace ComplexGeometry.SerreDuality

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [T2Space M] [CompactSpace M]
  (N : SheafOfModules.{0} (holomorphicStructureSheaf E M)) {r : ℕ} (hf : HasLocalFrames N r)

/-- Top-degree dual-bundle classes compute cohomology of top forms with values
in the dual module. -/
@[expose] def dualBundleDolbeaultSheafEquiv (l : ℕ) :
    dualBundleDolbeaultCohomology E M N hf (Module.finrank ℂ E) l ≃ₗ[ℂ]
      moduleCohomology (HolomorphicForm.coefficientSheaf (Module.finrank ℂ E) (moduleDual N)) l :=
  (dualDolbeaultEquiv E M (modelCoordinates E) N hf l).trans
    (moduleCohomologyEquiv l
      (HolomorphicForm.coefficientTopIso (coordinateBasis (modelCoordinates E)) (moduleDual N))).symm

/-- On a compact Hausdorff complex manifold of dimension `n`, compare Dolbeault classes of type
`(n, l)` of the dual of the recovered bundle with those of the bundle recovered from the dual
frames. Only the holomorphic degree `n` is covered. Corresponding classes have the same image in
sheaf cohomology, by `dualBundleRecoveredEquiv_apply`. -/
@[expose] def dualBundleRecoveredEquiv (l : ℕ) :
    dualBundleDolbeaultCohomology E M N hf (Module.finrank ℂ E) l ≃ₗ[ℂ]
      bundleDolbeaultCohomology E M (moduleDual N) hf.moduleDual (Module.finrank ℂ E) l :=
  (dualBundleDolbeaultSheafEquiv E M N hf l).trans
    (bundleDolbeaultSheafEquiv E M (moduleDual N) hf.moduleDual (Module.finrank ℂ E) l).symm

/-- The comparison of dual-bundle classes preserves sheaf cohomology. -/
theorem dualBundleRecoveredEquiv_apply (l : ℕ)
    (w : dualBundleDolbeaultCohomology E M N hf (Module.finrank ℂ E) l) :
    bundleDolbeaultSheafEquiv E M (moduleDual N) hf.moduleDual (Module.finrank ℂ E) l
        (dualBundleRecoveredEquiv E M N hf l w) = dualBundleDolbeaultSheafEquiv E M N hf l w := by
  exact (bundleDolbeaultSheafEquiv E M (moduleDual N) hf.moduleDual (Module.finrank ℂ E) l).apply_symm_apply _

/-- The class-preserving comparison of the two dual displays is unique. -/
theorem dualBundleRecoveredEquiv_unique (l : ℕ)
    (f : dualBundleDolbeaultCohomology E M N hf (Module.finrank ℂ E) l →ₗ[ℂ]
      bundleDolbeaultCohomology E M (moduleDual N) hf.moduleDual (Module.finrank ℂ E) l)
    (H : ∀ w, bundleDolbeaultSheafEquiv E M (moduleDual N) hf.moduleDual (Module.finrank ℂ E) l (f w) =
      dualBundleDolbeaultSheafEquiv E M N hf l w) :
    f = (dualBundleRecoveredEquiv E M N hf l).toLinearMap := by
  apply LinearMap.ext
  intro w
  apply (bundleDolbeaultSheafEquiv E M (moduleDual N) hf.moduleDual (Module.finrank ℂ E) l).injective
  exact (H w).trans (dualBundleRecoveredEquiv_apply E M N hf l w).symm

/-- The top-degree form obtained by evaluation of the bundle and dual-bundle
valued forms, in that order. -/
@[expose] def bundleEvaluationTopForm {q l : ℕ} (h : q + l = Module.finrank ℂ E)
    (v : bundleDolbeaultCycles E M N hf 0 q)
    (w : dualBundleDolbeaultCycles E M N hf (Module.finrank ℂ E) l) :
    typedForms E M (Module.finrank ℂ E) (Module.finrank ℂ E) :=
  formEquiv (modelCoordinates E) _ _
    (FormSheaf.wedgeCycle (Partners.evaluation (framedBundle E M (modelCoordinates E) N hf).data)
      v w h).val

/-- The evaluation integral is the integral of the resulting top form. -/
theorem bundleSerreIntegral_eq_integralTopForm {q l : ℕ} (h : q + l = Module.finrank ℂ E)
    (v : bundleDolbeaultCycles E M N hf 0 q)
    (w : dualBundleDolbeaultCycles E M N hf (Module.finrank ℂ E) l) :
    bundleSerreIntegral E M N hf v w =
      integralTopForm E M rfl (bundleEvaluationTopForm E M N hf h v w) := by
  let c := FormSheaf.wedgeCycle
    (Partners.evaluation (framedBundle E M (modelCoordinates E) N hf).data) v w h
  have hc := typedDolbeaultClass_eq_of_coordinates (modelCoordinates E)
    (toTopCycle E M rfl (bundleEvaluationTopForm E M N hf h v w)) c rfl
  have ht : integralTopForm E M rfl (bundleEvaluationTopForm E M N hf h v w) =
      canonicalTrace E M (modelCoordinates E)
        (canonicalDolbeaultEquiv E M (modelCoordinates E) (Module.finrank ℂ E)
          (dolbeaultClass c)) := by
    have ht₀ := topTrace_typedDolbeaultClass E M rfl
      (toTopCycle E M rfl (bundleEvaluationTopForm E M N hf h v w))
    change _ = integralTopForm E M rfl (bundleEvaluationTopForm E M N hf h v w) at ht₀
    rw [← ht₀, hc, topTrace_eq_canonicalTrace, scalarDolbeaultEquiv_top]
  exact (bundleSerreIntegral_eq_trace_coordinates E M N hf h v w).trans ht.symm

/-- The top-form pairing on Dolbeault classes is the integral of `v ∧ w`. -/
theorem topPairing_bundleDolbeault {q l : ℕ} (h : q + l = Module.finrank ℂ E)
    (v : bundleDolbeaultCycles E M N hf 0 q)
    (w : dualBundleDolbeaultCycles E M N hf (Module.finrank ℂ E) l) :
    topPairing E M rfl N hf h
      (bundleDolbeaultZeroEquiv E M N hf q (bundleDolbeaultClass E M N hf 0 q v))
      (dualBundleDolbeaultSheafEquiv E M N hf l
        (dualBundleDolbeaultClass E M N hf (Module.finrank ℂ E) l w)) =
      bundleSerreIntegral E M N hf v w := by
  rw [topPairing_eq_serrePairing E M N hf h (modelCoordinates E)]
  rw [show moduleCohomologyEquiv l
      (HolomorphicForm.coefficientTopIso (coordinateBasis (modelCoordinates E)) (moduleDual N))
      (dualBundleDolbeaultSheafEquiv E M N hf l
        (dualBundleDolbeaultClass E M N hf (Module.finrank ℂ E) l w)) =
      dualDolbeaultEquiv E M (modelCoordinates E) N hf l (dolbeaultClass w) from
        (moduleCohomologyEquiv l
          (HolomorphicForm.coefficientTopIso (coordinateBasis (modelCoordinates E)) (moduleDual N))).apply_symm_apply _]
  exact serrePairing_integral E M (modelCoordinates E) N hf
    (Tangent.Hermitian.choose (pure E M (modelCoordinates E))) h v w

/-- The top-form pairing is the trace of the Dolbeault class of the evaluation
product. -/
theorem topPairing_bundleDolbeault_eq_topTrace {q l : ℕ}
    (h : q + l = Module.finrank ℂ E) (v : bundleDolbeaultCycles E M N hf 0 q)
    (w : dualBundleDolbeaultCycles E M N hf (Module.finrank ℂ E) l) :
    topPairing E M rfl N hf h
      (bundleDolbeaultZeroEquiv E M N hf q (bundleDolbeaultClass E M N hf 0 q v))
      (dualBundleDolbeaultSheafEquiv E M N hf l
        (dualBundleDolbeaultClass E M N hf (Module.finrank ℂ E) l w)) =
      topTrace E M rfl (typedDolbeaultClass E M _ _
        (toTopCycle E M rfl (bundleEvaluationTopForm E M N hf h v w))) := by
  rw [topPairing_bundleDolbeault, bundleSerreIntegral_eq_integralTopForm]
  exact (topTrace_typedDolbeaultClass E M rfl
    (toTopCycle E M rfl (bundleEvaluationTopForm E M N hf h v w))).symm

/-- The pairing can also be evaluated after comparing with classes of the
bundle recovered from the dual module. -/
theorem topPairing_bundleDolbeault_recoveredDual {q l : ℕ}
    (h : q + l = Module.finrank ℂ E) (v : bundleDolbeaultCycles E M N hf 0 q)
    (w : dualBundleDolbeaultCycles E M N hf (Module.finrank ℂ E) l) :
    topPairing E M rfl N hf h
      (bundleDolbeaultZeroEquiv E M N hf q (bundleDolbeaultClass E M N hf 0 q v))
      (bundleDolbeaultSheafEquiv E M (moduleDual N) hf.moduleDual (Module.finrank ℂ E) l
        (dualBundleRecoveredEquiv E M N hf l
          (dualBundleDolbeaultClass E M N hf (Module.finrank ℂ E) l w))) =
      bundleSerreIntegral E M N hf v w := by
  rw [dualBundleRecoveredEquiv_apply, topPairing_bundleDolbeault]

end ComplexGeometry.SerreDuality
