module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.BaseForm
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.ScalarForms
public import ANNS.ChapterIII.SerreOnClasses
public import ANNS.ChapterIII.BundleBaseChange

/-!
# Integration of scalar forms

The integral of a scalar form equals the pairing of the constant function one
with the corresponding form in the trivial line bundle.
-/

@[expose] public noncomputable section

open TopologicalSpace Set
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII ANNS.ChapterII
open HolBundle HolBundle.Presentation HolBundle.Presentation.Display
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped Topology Manifold ContDiff Bundle Matrix

namespace ComplexGeometry.ANNSComparison.ScalarForm

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (ComplexTangent.H r) V)]
variable {P : Presentation A V r} {U : Opens X} {p q : ℕ}

variable (A) in
/-- Multiplication as a pairing of the trivial line bundle with itself. -/
def multiply : Partners (trivialLine A) (trivialLine A) where
  pair x := LinearMap.mk₂ ℂ (fun (w v : ComplexTangent.H 1) ↦ w 0 * v 0)
    (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ mul_assoc _ _ _)
    (fun _ _ _ ↦ mul_add _ _ _) (fun _ _ _ ↦ mul_left_comm _ _ _)
  local_pair x := ⟨(),(),mem_univ x,mem_univ x,fun y _ _ w v ↦ by
    change (ProductBundle.bundle A 1).read () y w ⬝ᵥ (ProductBundle.bundle A 1).read () y v = _
    rw [ProductBundle.read]
    exact Fin.sum_univ_one _⟩

variable (A) in
/-- The constant function one, as a form of type `(0,0)`. It is the constant
section of the trivial line. -/
def unitForm (U : Opens X) : (trivialLine A).Form U 0 0 :=
  ((trivialLine A).sectionKernel U (lineUnit A U)).val

theorem dbar_unitForm (U : Opens X) : (trivialLine A).dbar U 0 0 (unitForm A U) = 0 :=
  ((trivialLine A).sectionKernel U (lineUnit A U)).property

theorem point_toForm (α : P.BaseForm U) (hα : ∀ a, α.val a ∈ degree a.val.domain p q)
    (a : P.Inside U) {x : X} (hx : x ∈ a.val.base) (i : Fin 1) :
    Form.point (toForm α hα) (display a.val) x i =
      Bidegree.evaluate a.val.domain (a.val.e x) (α.val a) := by
  rw [Form.point_eq _ (display a.val) a.property hx,toForm_val]
  rfl

theorem point_unitForm (a : P.Display) {x : X} (hx : x ∈ a.base) (hu : x ∈ U) (i : Fin 1) :
    Form.point (unitForm A U) (display a) x i = 1 := by
  refine ((trivialLine A).sectionKernel_eval _ (display a) hx hu i).trans ?_
  have h₁ : (display a).frame.read x ((trivialLine A).predicate.ev (lineUnit A U) ⟨x,hu⟩) i = 1 := by
    refine (congrFun ((trivialLine A).read_localFrame (i := ()) (mem_univ x) _) i).trans ?_
    change (ProductBundle.bundle A 1).read () x _ i = 1
    rw [ProductBundle.read]
    exact lineUnit_value ⟨x,hu⟩ i
  exact (congrArg (fun c : ℂ ↦ c • (1 : Bidegree.Alg a.dim)) h₁).trans (one_smul _ _)

private theorem write_display (a : P.Display) (x : X) (v : ComplexTangent.H 1) :
    (display a).frame.write x v = v := by
  refine ((trivialLine A).write_localFrame (i := ()) (mem_univ x) v).trans ?_
  change (ProductBundle.bundle A 1).write () x v = v
  rw [ProductBundle.write]
  rfl

private theorem multiply_coefficient (a : P.Display) (x : X) (i j : Fin 1) :
    ((multiply A).display (display a)).coefficient (display a) i j x = 1 := by
  change ((multiply A).frame (display a).frame).read x ((display a).frame.write x (Pi.single j 1)) i = 1
  rw [(multiply A).frame_read _ (mem_univ x),write_display,write_display]
  rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
  change (Pi.single 0 1 : ComplexTangent.H 1) 0 * (Pi.single 0 1 : ComplexTangent.H 1) 0 = 1
  simp

/-- Multiplication by the constant one gives back the scalar form. -/
private theorem evaluate_multiply_unitForm (f : (trivialLine A).Form U p q) (d : P.Inside U) {x : X}
    (hx : x ∈ d.val.base) :
    Bidegree.evaluate d.val.domain (d.val.e x)
      ((multiply A).localWedge f (unitForm A U) ⟨display d.val,d.property⟩) =
        Form.point f (display d.val) x 0 := by
  let a : (trivialLine A).Inside U := ⟨display d.val,d.property⟩
  refine ((multiply A).localWedge_point f (unitForm A U) a hx).trans ?_
  rw [Fin.sum_univ_one]
  have h₁ : Form.point (unitForm A U) (display d.val) x 0 = 1 := point_unitForm d.val hx (d.property hx) 0
  have h₂ := Form.point_change f ((multiply A).display (display d.val)) (display d.val)
    hx hx (d.property hx) 0
  rw [Fin.sum_univ_one,multiply_coefficient d.val x,one_smul] at h₂
  refine (congrArg₂ (· * ·) h₂ h₁).trans ((mul_one _).trans ?_)
  exact (congrArg (fun J ↦ Bidegree.back J (Form.point f (display d.val) x 0))
    ((display d.val).coords_self hx)).trans (Bidegree.back_one _)

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {n : ℕ} {b : A.Pure n} (g : Fundamental.Metric b)

/-- Pairing the form with the constant one gives the integral of the scalar form. -/
theorem integrate_toForm (α : P.BaseForm ⊤) (hα : ∀ a, α.val a ∈ degree a.val.domain p q) :
    (multiply A).integrate g (toForm α hα) (unitForm A ⊤) = Hodge.integral g α := by
  unfold Partners.integrate Hodge.integral
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  obtain ⟨a,ha⟩ := Hodge.inside P (U := ⊤) (x := y) trivial
  rw [Hodge.value_eq g α a ha,
    Hodge.value_eq g _ (⟨display a.val,a.property⟩ : (trivialLine A).Inside ⊤) ha]
  have he := (evaluate_multiply_unitForm (toForm α hα) a ha).trans (point_toForm α hα a ha 0)
  exact congrArg (Hodge.quotient ((a.val.baseMetric g).m (a.val.e y))) he

end ComplexGeometry.ANNSComparison.ScalarForm
