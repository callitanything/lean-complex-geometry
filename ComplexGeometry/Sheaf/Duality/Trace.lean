module

public import ComplexGeometry.Sheaf.Duality.Pairing
public import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.Wedge
public import ANNS.ChapterIII.ExcessDolbeault
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.BaseFormIntegral

/-!
# The trace by integration

Integration of forms of type `(n,n)` gives a trace on the top cohomology of
the canonical line. The duality pairing is the trace of the product `v ∧ w` of
forms, contracted by evaluation, with the form in the bundle on the left.
-/

public noncomputable section

open Module TopologicalSpace IsManifold CategoryTheory
open scoped ContDiff Manifold
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open HolBundle HolBundle.Presentation Bidegree.WithFrame Bidegree.WithFrame.Connection
open ComplexGeometry ComplexGeometry.ANNSComparison HolomorphicModule AnalyticGeometry.CartanSerre

namespace ComplexGeometry.SerreDuality

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Forms

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {n r : ℕ}

/-- A form of type `(n,n)` as a closed form. In dimension `n` its derivative
has type `(n,n+1)` and vanishes. -/
@[expose] def topForm (b : A.Pure n) (f : (Line.trivial A).data.Form ⊤ n n) :
    closedDolbeaultForms (Line.trivial A).data n n :=
  ⟨f,Hodge.form_excess b (.inr (Nat.lt_succ_self n)) _⟩

variable {B : HolBundle.Object A r} {q l : ℕ}

variable [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {b : A.Pure n} (g : Fundamental.Metric b)

/-- Integration on classes of scalar forms of type `(n,n)`. It is the pairing
with the constant function one. -/
@[expose] def formTrace : presentationDolbeaultCohomology (Line.trivial A).data n n →ₗ[ℂ] ℂ :=
  (ScalarForm.multiply A).pairingDol g 0 0 n n
    (dolbeaultClass ⟨ScalarForm.unitForm A ⊤,ScalarForm.dbar_unitForm ⊤⟩)

theorem formTrace_independent (G : Fundamental.Metric b) : formTrace g = formTrace G :=
  LinearEquiv.congr_fun ((ScalarForm.multiply A).dolIso_independent g G (Nat.zero_add n)
    (Nat.zero_add n)) _

/-- The trace of a scalar form read in the frames of a bundle is its integral. -/
theorem formTrace_toForm (α : B.data.BaseForm ⊤)
    (hα : ∀ a, α.val a ∈ degree a.val.domain n n) :
    formTrace g (dolbeaultClass (topForm b (ScalarForm.toForm α hα))) = Hodge.integral g α :=
  ScalarForm.integrate_toForm g α hα

/-- The integral of the product `v ∧ w` of closed forms is the trace of its class. -/
theorem pairingDol_eq_formTrace (h : q + l = n) (v : closedDolbeaultForms B.data 0 q)
    (w : closedDolbeaultForms (Dual.bundle B.data).data n l) :
    (Partners.evaluation B.data).flip.pairingDol g n l 0 q (dolbeaultClass w) (dolbeaultClass v) =
      formTrace g (dolbeaultClass (FormSheaf.wedgeCycle (Partners.evaluation B.data) v w h)) :=
  (formTrace_toForm (B := Dual.bundle B.data) g _ _).symm

end Forms

/-- The integral trace of a Dolbeault class of top-degree scalar forms on a compact Hausdorff
space. A pure atlas and its metric are supplied. The Borel structure is used internally. The space
lies in `Type` because the atlas construction uses that universe. -/
@[expose] def dolbeaultTrace {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : Atlas X} {n : ℕ} {b : A.Pure n} (g : Fundamental.Metric b) :
    presentationDolbeaultCohomology (Line.trivial A).data n n →ₗ[ℂ] ℂ :=
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  formTrace g

/-- On a compact Hausdorff space with any Borel measurable structure, the integral trace
agrees with `formTrace`. -/
theorem dolbeaultTrace_eq_formTrace {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Atlas X} {n : ℕ} {b : A.Pure n}
    (g : Fundamental.Metric b) : dolbeaultTrace g = formTrace g := by
  have h : ‹MeasurableSpace X› = borel X := BorelSpace.measurable_eq
  cases h
  rfl

/-- On a compact Hausdorff space, the integral trace does not depend on the metric. -/
theorem dolbeaultTrace_independent {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : Atlas X} {n : ℕ} {b : A.Pure n} (g G : Fundamental.Metric b) :
    dolbeaultTrace g = dolbeaultTrace G := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  exact formTrace_independent g G

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [CompactSpace M] {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))

/-- The trace on the top cohomology of the canonical line, by integration of
forms of type `(n,n)` for the complex orientation. No power of `2πi` enters. It
is defined with the coordinates `e`. A change of coordinates acts by a determinant, as shown by
`canonicalTrace_change`. On compact connected curves, `canonicalTrace_eq_serreTrace` gives
`-2πi e(1)` times the residue trace. -/
@[expose] def canonicalTrace : (canonicalLine E M).cohomology n →ₗ[ℂ] ℂ :=
  let := borel M
  let : BorelSpace M := ⟨rfl⟩
  (formTrace (Tangent.Hermitian.choose (ANNSComparison.pure E M e))).comp
    (canonicalDolbeaultEquiv E M e n).symm.toLinearMap

/-- On a compact Hausdorff complex manifold, the trace on classes of forms may be computed with
any metric in the fixed linear coordinates `e`. -/
theorem canonicalTrace_dolbeault (g : Fundamental.Metric (ANNSComparison.pure E M e))
    (w : presentationDolbeaultCohomology (Line.trivial (coordinateAtlas E M e)).data n n) :
    canonicalTrace E M e (canonicalDolbeaultEquiv E M e n w) =
      dolbeaultTrace g w := by
  let := borel M
  let : BorelSpace M := ⟨rfl⟩
  change formTrace (A := coordinateAtlas E M e) _ ((canonicalDolbeaultEquiv E M e n).symm
    (canonicalDolbeaultEquiv E M e n w)) = formTrace g w
  rw [LinearEquiv.symm_apply_apply,
    formTrace_independent (Tangent.Hermitian.choose (ANNSComparison.pure E M e)) g]

/-- The trace of the class of a scalar form is its integral, for any metric. -/
theorem canonicalTrace_toForm (g : Fundamental.Metric (ANNSComparison.pure E M e)) {r : ℕ}
    {B : HolBundle.Object (coordinateAtlas E M e) r} (α : B.data.BaseForm ⊤)
    (hα : ∀ a, α.val a ∈ degree a.val.domain n n) :
    let := borel M
    let : BorelSpace M := ⟨rfl⟩
    canonicalTrace E M e (canonicalDolbeaultEquiv E M e n
      (dolbeaultClass (topForm (ANNSComparison.pure E M e) (ScalarForm.toForm α hα)))) =
        Hodge.integral g α := by
  let := borel M
  let : BorelSpace M := ⟨rfl⟩
  exact (canonicalTrace_dolbeault E M e g _).trans (formTrace_toForm g α hα)

variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M)) {r : ℕ} (hf : HasLocalFrames N r)

/-- On closed forms the duality pairing is the trace of the product `v ∧ w`,
contracted by evaluation. -/
theorem serrePairing_eq_trace {q l : ℕ} (h : q + l = n)
    (v : closedDolbeaultForms (framedBundle E M e N hf).data 0 q)
    (w : closedDolbeaultForms (Dual.bundle (framedBundle E M e N hf).data).data n l) :
    serrePairing E M e N hf h (dolbeaultEquiv E M e N hf q (dolbeaultClass v))
      (dualDolbeaultEquiv E M e N hf l (dolbeaultClass w)) =
      canonicalTrace E M e (canonicalDolbeaultEquiv E M e n
        (dolbeaultClass (FormSheaf.wedgeCycle
          (Partners.evaluation (framedBundle E M e N hf).data) v w h))) := by
  let := borel M
  let : BorelSpace M := ⟨rfl⟩
  let g := Tangent.Hermitian.choose (ANNSComparison.pure E M e)
  exact (serrePairing_dolbeault E M e N hf g h _ _).trans
    ((pairingDol_eq_formTrace g h v w).trans (canonicalTrace_dolbeault E M e g _).symm)

end ComplexGeometry.SerreDuality
