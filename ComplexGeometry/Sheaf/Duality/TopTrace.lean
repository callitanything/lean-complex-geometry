module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Form.Canonical
public import ComplexGeometry.Sheaf.Duality.Trace
public import ComplexGeometry.Manifold.Hermitian.Dolbeault
import ComplexGeometry.Sheaf.Duality.IntegralIndependence

/-!
# The trace on the cohomology of top holomorphic forms

The trace is defined by integration and is independent of the linear model coordinates.
The trace and integral use a compact Hausdorff complex manifold. The model and manifold are in
`Type` because the typed-form and sheaf-cohomology comparisons use universe-zero sheaves.
The closedness of a top-degree typed form does not require compactness or Hausdorffness.
-/

public noncomputable section

open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.FormComparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open HolBundle HolBundle.Presentation TopologicalSpace CategoryTheory
open ComplexGeometry.HermitianMetric ANNS
open scoped Manifold ContDiff Topology

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.SerreDuality

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {n : ℕ} (e e' : E ≃L[ℂ] (Fin n → ℂ))

private def relabelCycles (v : closedDolbeaultForms (trivialData E M e) n n) :
    closedDolbeaultForms (trivialData E M e') n n :=
  ⟨relabel e e' v.val, by
    change (trivialData E M e').dbar ⊤ n n (relabel e e' v.val) = 0
    rw [dbar_relabel]
    have hv : (trivialData E M e).dbar ⊤ n n v.val = 0 := v.property
    rw [hv, map_zero]⟩

private theorem trace_relabel_class (v : closedDolbeaultForms (trivialData E M e) n n)
    (g : Fundamental.Metric (pure E M e)) (g' : Fundamental.Metric (pure E M e')) :
    dolbeaultTrace g' (dolbeaultClass (relabelCycles e e' v)) =
      dolbeaultTrace g (dolbeaultClass v) := by
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  exact scalarIntegral_relabel e e' v.val g g'

private def traceOfCoordinates
    (g : Fundamental.Metric (pure E M e)) :
    moduleCohomology (HolomorphicForm.moduleSheaf E M n) n →ₗ[ℂ] ℂ :=
  (dolbeaultTrace g).comp (scalarDolbeaultEquiv E M e n n).symm.toLinearMap

private theorem traceOfCoordinates_independent
    (g : Fundamental.Metric (pure E M e)) (g' : Fundamental.Metric (pure E M e')) :
    traceOfCoordinates e g = traceOfCoordinates e' g' := by
  ext x
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ ((scalarDolbeaultEquiv E M e n n).symm x)
  have hx : scalarDolbeaultEquiv E M e n n (dolbeaultClass v) = x := by
    change scalarDolbeaultEquiv E M e n n (Submodule.Quotient.mk v) = x
    rw [hv]
    exact (scalarDolbeaultEquiv E M e n n).apply_symm_apply x
  have hrel := scalarDolbeaultEquiv_relabel e e' v (relabelCycles e e' v) rfl
  change dolbeaultTrace g ((scalarDolbeaultEquiv E M e n n).symm x) =
    dolbeaultTrace g' ((scalarDolbeaultEquiv E M e' n n).symm x)
  rw [← hx, LinearEquiv.symm_apply_apply, hrel, LinearEquiv.symm_apply_apply]
  exact (trace_relabel_class e e' v g g').symm

private theorem traceOfCoordinates_eq_canonical
    (g : Fundamental.Metric (pure E M e))
    (x : moduleCohomology (HolomorphicForm.moduleSheaf E M n) n) :
    traceOfCoordinates e g x = canonicalTrace E M e
      (moduleCohomologyMap n (HolomorphicForm.topIso M (coordinateBasis e)).hom x) := by
  let v := (scalarDolbeaultEquiv E M e n n).symm x
  have h := scalarDolbeaultEquiv_top E M e n v
  have hv : scalarDolbeaultEquiv E M e n n v = x := LinearEquiv.apply_symm_apply _ x
  rw [hv] at h
  change dolbeaultTrace g v = _
  exact (canonicalTrace_dolbeault E M e g v).symm.trans (congrArg (canonicalTrace E M e) h.symm)

private def traceCoordinates (d : Module.finrank ℂ E = n) : E ≃L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [d])

/-- Integration defines a trace on the top cohomology of the sheaf of top holomorphic forms
on a compact Hausdorff complex manifold. The dimension equality identifies the degree with the
model dimension. The model and manifold lie in `Type` as required by the sheaf comparison. -/
def topTrace (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M] {n : ℕ} (d : Module.finrank ℂ E = n) :
    moduleCohomology (HolomorphicForm.moduleSheaf E M n) n →ₗ[ℂ] ℂ :=
  let e : E ≃L[ℂ] (Fin n → ℂ) := traceCoordinates d
  traceOfCoordinates e (Tangent.Hermitian.choose (pure E M e))

variable (E M) in
private theorem topTrace_eq_canonicalTrace_aux (d : Module.finrank ℂ E = n)
    (x : moduleCohomology (HolomorphicForm.moduleSheaf E M n) n) :
    topTrace E M d x = canonicalTrace E M e
      (moduleCohomologyMap n (HolomorphicForm.topIso M (coordinateBasis e)).hom x) := by
  unfold topTrace
  refine (LinearMap.congr_fun (traceOfCoordinates_independent (traceCoordinates d) e
    (Tangent.Hermitian.choose _) (Tangent.Hermitian.choose _)) x).trans ?_
  exact traceOfCoordinates_eq_canonical e (Tangent.Hermitian.choose _) x

variable (E M) in
/-- The top-form trace agrees with the canonical-line trace after evaluation in any supplied
linear coordinates. The identification of top forms with the canonical line by
`HolomorphicForm.topIso` uses the chosen coordinates. -/
theorem topTrace_eq_canonicalTrace
    (x : moduleCohomology (HolomorphicForm.moduleSheaf E M n) n) :
    topTrace E M (e.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun ℂ)) x = canonicalTrace E M e
      (moduleCohomologyMap n (HolomorphicForm.topIso M (coordinateBasis e)).hom x) :=
  topTrace_eq_canonicalTrace_aux E M e (e.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun ℂ)) x


section Typed
variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M]

omit [T2Space M] [CompactSpace M] in
/-- Every smooth form of type `(n,n)` is `∂̄`-closed when the complex model has dimension `n`. -/
theorem typedDelBar_top {n : ℕ} (d : Module.finrank ℂ E = n) (φ : typedForms E M n n) :
    typedDelBar E M n n φ = 0 := by
  subst n
  apply (formEquiv (modelCoordinates E) (Module.finrank ℂ E) (Module.finrank ℂ E + 1)).symm.injective
  rw [formEquiv_symm_typedDelBar, LinearEquiv.map_zero]
  exact Hodge.form_excess (pure E M (modelCoordinates E)) (.inr (Nat.lt_succ_self _)) _

omit [T2Space M] [CompactSpace M] in
/-- Regard a top-degree typed form as a `∂̄`-closed form. -/
@[expose] noncomputable def toTopCycle {n : ℕ} (d : Module.finrank ℂ E = n) :
    typedForms E M n n →ₗ[ℂ] typedDolbeaultCycles E M n n :=
  LinearMap.codRestrict _ LinearMap.id (fun φ ↦ typedDelBar_top E M d φ)

/-- Integration of a smooth form of type `(n, n)`, for the complex orientation, on a compact
Hausdorff complex manifold of dimension `n`. It is defined as `topTrace` of the class of the form.
By `integralTopForm_eq_coordinates` in `ComplexGeometry.Sheaf.Duality.TopTraceCoordinates`, it is
the integral of the scalar form in any linear coordinates and for any Hermitian metric, without a
further factor. The model and manifold are in `Type`, as required by the typed-form and
sheaf-cohomology constructions. -/
noncomputable def integralTopForm {n : ℕ} (d : Module.finrank ℂ E = n) :
    typedForms E M n n →ₗ[ℂ] ℂ :=
  (topTrace E M d).comp ((typedDolbeaultClass E M n n).comp (toTopCycle E M d))

/-- The trace of the Dolbeault class of a top-degree form equals its integral. -/
theorem topTrace_typedDolbeaultClass {n : ℕ} (d : Module.finrank ℂ E = n)
    (φ : typedDolbeaultCycles E M n n) :
    topTrace E M d (typedDolbeaultClass E M n n φ) = integralTopForm E M d φ.val := by
  change topTrace E M d (typedDolbeaultClass E M n n φ) =
    topTrace E M d (typedDolbeaultClass E M n n (toTopCycle E M d φ.val))
  apply congrArg (fun c ↦ topTrace E M d (typedDolbeaultClass E M n n c))
  exact Subtype.ext rfl


omit [T2Space M] [CompactSpace M] in
/-- The underlying form of `toTopCycle` is the original form. -/
theorem toTopCycle_apply {n : ℕ} (d : Module.finrank ℂ E = n) (φ : typedForms E M n n) :
    (toTopCycle E M d φ).val = φ := rfl

end Typed

end ComplexGeometry.SerreDuality
