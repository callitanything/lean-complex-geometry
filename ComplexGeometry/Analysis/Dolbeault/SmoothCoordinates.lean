module

public import ComplexGeometry.Analysis.Dolbeault.PointCoordinates

/-!
# Smooth point coordinates of bundle-valued forms
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe
open HolBundle.Presentation.FormTopology
open scoped ContDiff Manifold Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.DolCoordinates

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} {U : Opens X} {p q : ℕ}

theorem eval_frame (a : P.Display) (x : X) (hx : x ∈ a.base)
    (v : P.Form a.base p q) (i : Slot a.dim r p q) :
    eval a x v i = ((frameCoeffs a p q v) i.1 i.2.1 i.2.2).val (a.e x) := by
  let f := frameCoeffs a p q v
  let w : Slot a.dim r p q → ℂ := fun i ↦ (f i.1 i.2.1 i.2.2).val (a.e x)
  have hp : (fun j ↦ Form.point v a x j) = vector w := by
    funext j
    rw [vector_apply a]
    conv_lhs => rw [← (frameCoeffs a p q).symm_apply_apply v]
    exact point_formula a p q f hx j
  change coord i (fun j ↦ Form.point v a x j) = w i
  rw [hp]
  exact coord_vector w i


theorem eval_cut (a : P.Display) (x : X) (ha : x ∈ a.base) (hu : x ∈ U)
    (v : P.Form U p q) : eval (a.cut U) x v = eval a x v := by
  funext i
  change coord i (fun j ↦ Form.point v (a.cut U) x j) =
    coord i (fun j ↦ Form.point v a x j)
  congr 1
  funext j
  exact Form.point_cut v a U ha hu hu j

theorem eval_restrict {T : Opens X} (a : P.Display) (x : X) (ha : x ∈ a.base)
    (ht : x ∈ T) (k : T ≤ U) (v : P.Form U p q) :
    eval a x (P.restrictForm p q k v) = eval a x v := by
  funext i
  change coord i (fun j ↦ Form.point (P.restrictForm p q k v) a x j) =
    coord i (fun j ↦ Form.point v a x j)
  congr 1
  funext j
  exact Form.point_restrict v a k ha ht j

/-- Point coordinates on the cut display are its smooth frame coefficients. -/
theorem eval_chart (a : P.Display) (v : P.Form U p q) (z : H a.dim)
    (hz : z ∈ (a.cut U).domain) (i : Slot a.dim r p q) :
    eval a (a.e.symm z) v i =
      ((frameCoeffs (a.cut U) p q (P.restrictForm p q (a.cut_in U) v))
        i.1 i.2.1 i.2.2).val z := by
  have hx : a.e.symm z ∈ (a.cut U).base := (a.cut U).from_domain hz
  have ha : a.e.symm z ∈ a.base := hx.1
  have hu : a.e.symm z ∈ U := hx.2
  rw [← eval_cut a _ ha hu v, ← eval_restrict (a.cut U) _ hx hx (a.cut_in U) v]
  rw [eval_frame (a.cut U) _ hx]
  change ((frameCoeffs (a.cut U) p q (P.restrictForm p q (a.cut_in U) v))
    i.1 i.2.1 i.2.2).val (a.e (a.e.symm z)) = _
  rw [a.e.right_inv hz.1]


/-- Evaluation is smooth in the coordinates of the cut display. -/
theorem eval_contDiffOn (a : P.Display) (v : P.Form U p q) :
    ContDiffOn ℝ ∞ (fun z : H a.dim ↦ eval a (a.e.symm z) v)
      {z : H a.dim | z ∈ a.e.target ∧ a.e.symm z ∈ a.base ∧ a.e.symm z ∈ U} := by
  apply contDiffOn_pi.mpr
  intro i
  apply (((frameCoeffs (a.cut U) p q (P.restrictForm p q (a.cut_in U) v))
    i.1 i.2.1 i.2.2).property.1).congr
  intro z hz
  exact eval_chart a v z hz i

/-- Each transition applied to a fixed coordinate vector is smooth on the overlap. -/
theorem transition_contDiffOn (a b : P.Display) (w : Slot b.dim r p q → ℂ) :
    ContDiffOn ℝ ∞ (fun z : H a.dim ↦ transition a b (a.e.symm z) p q w)
      {z : H a.dim | z ∈ a.e.target ∧ a.e.symm z ∈ a.base ∧ a.e.symm z ∈ b.base} := by
  apply (eval_contDiffOn a (constantForm b p q w)).congr
  intro z hz
  have hx : a.e.symm z ∈ (a.cut b.base).base := (a.cut b.base).from_domain hz
  have he := transition_apply a b (a.e.symm z) hx.1 hx.2 hx.2 (constantForm b p q w)
  rw [eval_constant b _ hx.2 w] at he
  exact he


/-- Rearrange slot-indexed functions as the frame coefficient family. -/
def slotCoeffs (a : P.Display) (p q : ℕ) :
    (Slot a.dim r p q → smooth a) →ₗ[ℂ] Coeff a p q where
  toFun f i J K := f (i,J,K)
  map_add' f g := by funext i J K; rfl
  map_smul' c f := by funext i J K; rfl

/-- Reconstruct a local form from smooth functions indexed by coordinate slots. -/
def formOfCoeffs (a : P.Display) (p q : ℕ) :
    (Slot a.dim r p q → smooth a) →ₗ[ℂ] P.Form a.base p q :=
  (frameCoeffs a p q).symm.toLinearMap.comp (slotCoeffs a p q)

/-- Point evaluation recovers the prescribed smooth coefficient functions. -/
theorem eval_formOfCoeffs (a : P.Display) (x : X) (hx : x ∈ a.base)
    (f : Slot a.dim r p q → smooth a) (i : Slot a.dim r p q) :
    eval a x (formOfCoeffs a p q f) i = (f i).val (a.e x) := by
  rw [eval_frame a x hx]
  simp [formOfCoeffs, slotCoeffs]

end ComplexGeometry.DolCoordinates
