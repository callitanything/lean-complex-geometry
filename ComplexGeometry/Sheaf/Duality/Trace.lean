module

public import ComplexGeometry.Sheaf.Duality.Pairing
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.BaseFormIntegral
public import ANNS.ChapterIII.ExcessDolbeault

/-!
# The trace by integration

Integration of forms of type `(n,n)` gives a trace on the top cohomology of
the canonical line. The duality pairing is the trace of the product of forms,
contracted by evaluation. The product is formed on differential forms. Its
relation to a cup product on sheaf cohomology, and the compatibility of the
comparison maps with the evaluation of the coefficient sheaves, are not proved.
-/

@[expose] public noncomputable section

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
def topForm (b : A.Pure n) (f : (Line.trivial A).data.Form ⊤ n n) :
    closedDolbeaultForms (Line.trivial A).data n n :=
  ⟨f,Hodge.form_excess b (.inr (Nat.lt_succ_self n)) _⟩

variable {B : HolBundle.Object A r} {q l : ℕ}

/-- The product of a form in the dual bundle and a form in the bundle, contracted
by evaluation. It is a scalar form of type `(n,n)`. -/
def contract (h : q + l = n) (w : (Dual.bundle B.data).data.Form ⊤ n l)
    (v : B.data.Form ⊤ 0 q) : (Line.trivial A).data.Form ⊤ n n :=
  ScalarForm.toForm ((Partners.evaluation B.data).wedge w v) fun a ↦ by
    have hw : (Partners.evaluation B.data).localWedge w v a ∈
        degree a.val.domain (n + 0) (l + q) :=
      Submodule.sum_mem _ fun i _ ↦
        let u : Local a.val.domain := w.val ((Partners.evaluation B.data).inside a) i
        have hi : u ∈ degree a.val.domain n l :=
          w.property.2 _ ((Partners.evaluation B.data).inside a).property i
        wedge_degree (U := a.val.domain) hi (v.property.2 _ a.property i)
    rwa [Nat.add_zero,Nat.add_comm l q,h] at hw

variable [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {b : A.Pure n} (g : Fundamental.Metric b)

/-- Integration on classes of scalar forms of type `(n,n)`. It is the pairing
with the constant function one. -/
def formTrace : Dolbeault.Dol (Line.trivial A).data n n →ₗ[ℂ] ℂ :=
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

/-- The duality pairing of closed forms is the trace of their product. -/
theorem pairingDol_eq_formTrace (h : q + l = n) (v : closedDolbeaultForms B.data 0 q)
    (w : closedDolbeaultForms (Dual.bundle B.data).data n l) :
    (Partners.evaluation B.data).pairingDol g 0 q n l (dolbeaultClass v) (dolbeaultClass w) =
      formTrace g (dolbeaultClass (topForm b (contract h w.val v.val))) :=
  (formTrace_toForm g _ _).symm

end Forms

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [CompactSpace M] {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))

/-- The trace on the top cohomology of the canonical line, by integration of
forms of type `(n,n)` for the complex orientation. No power of `2πi` enters. It
is defined with the coordinates `e`. A change of `e` should multiply it by a
determinant. This is not proved here. -/
def canonicalTrace : (canonicalLine E M).cohomology n →ₗ[ℂ] ℂ :=
  let := borel M
  let : BorelSpace M := ⟨rfl⟩
  (formTrace (Tangent.Hermitian.choose (ANNSComparison.pure E M e))).comp
    (canonicalDolbeaultEquiv E M e n).symm.toLinearMap

/-- The trace on classes of forms may be computed with any metric. -/
theorem canonicalTrace_dolbeault (g : Fundamental.Metric (ANNSComparison.pure E M e))
    (w : Dolbeault.Dol (Line.trivial (coordinateAtlas E M e)).data n n) :
    let := borel M
    let : BorelSpace M := ⟨rfl⟩
    canonicalTrace E M e (canonicalDolbeaultEquiv E M e n w) =
      formTrace (A := coordinateAtlas E M e) g w := by
  let := borel M
  let : BorelSpace M := ⟨rfl⟩
  change formTrace (A := coordinateAtlas E M e) _ ((canonicalDolbeaultEquiv E M e n).symm
    (canonicalDolbeaultEquiv E M e n w)) = _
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

/-- On closed forms the duality pairing is the trace of the product, contracted
by evaluation, with the form in the dual bundle on the left. -/
theorem serrePairing_eq_trace {q l : ℕ} (h : q + l = n)
    (v : closedDolbeaultForms (framedBundle E M e N hf).data 0 q)
    (w : closedDolbeaultForms (Dual.bundle (framedBundle E M e N hf).data).data n l) :
    serrePairing E M e N hf h (dolbeaultEquiv E M e N hf q (dolbeaultClass v))
      (dualDolbeaultEquiv E M e N hf l (dolbeaultClass w)) =
      canonicalTrace E M e (canonicalDolbeaultEquiv E M e n
        (dolbeaultClass (topForm (ANNSComparison.pure E M e) (contract h w.val v.val)))) := by
  let := borel M
  let : BorelSpace M := ⟨rfl⟩
  let g := Tangent.Hermitian.choose (ANNSComparison.pure E M e)
  exact (serrePairing_dolbeault E M e N hf g h _ _).trans
    ((pairingDol_eq_formTrace g h v w).trans (canonicalTrace_dolbeault E M e g _).symm)

end ComplexGeometry.SerreDuality
