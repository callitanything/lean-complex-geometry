module

public import ANNS.ChapterIII.ColumnCoordinates
public import ANNS.ChapterIII.DolbeaultCoefficientEvaluation

/-!
# Point coordinates for bundle-valued forms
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

/-- The coordinate vector of a form at a point in a display. -/
def eval (a : P.Display) (x : X) : P.Form U p q →ₗ[ℂ] (Slot a.dim r p q → ℂ) where
  toFun v i := coord i (fun j ↦ Form.point v a x j)
  map_add' v w := by
    funext i
    change coord i (fun j ↦ Form.point (v+w) a x j) = _
    rw [show (fun j ↦ Form.point (v+w) a x j) =
      (fun j ↦ Form.point v a x j) + (fun j ↦ Form.point w a x j) by
        funext j; exact Form.point_add v w a x j]
    exact map_add _ _ _
  map_smul' c v := by
    funext i
    change coord i (fun j ↦ Form.point (c • v) a x j) = _
    rw [show (fun j ↦ Form.point (c • v) a x j) =
      c • (fun j ↦ Form.point v a x j) by
        funext j; exact Form.point_smul v a x j c]
    exact map_smul _ _ _

/-- Coordinates determine the whole column at any point of the form domain. -/
theorem eval_expand (a : P.Display) (x : X) (hx : x ∈ a.base) (hu : x ∈ U)
    (v : P.Form U p q) : vector (eval a x v) = fun j ↦ Form.point v a x j := by
  apply expand
  intro j
  exact Form.point_degree v a hx hu j

/-- A constant on the chart domain, extended by zero outside it. -/
def constantSmooth (a : P.Display) : ℂ →ₗ[ℂ] smooth a where
  toFun c := ⟨(a.domain : Set (H a.dim)).indicator (fun _ ↦ c),
    contDiffOn_const.congr (fun x hx ↦ Set.indicator_of_mem hx _),
    fun _ hx ↦ Set.indicator_of_notMem hx _⟩
  map_add' c d := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ a.domain <;> simp [hx]
  map_smul' c d := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ a.domain <;> simp [hx]

/-- Constant smooth coefficient functions for a coordinate vector. -/
def constantCoeffs (a : P.Display) (p q : ℕ) :
    (Slot a.dim r p q → ℂ) →ₗ[ℂ] Coeff a p q where
  toFun w i J K := constantSmooth a (w (i,J,K))
  map_add' w v := by
    funext i J K
    exact map_add (constantSmooth a) (w (i,J,K)) (v (i,J,K))
  map_smul' c w := by
    funext i J K
    exact map_smul (constantSmooth a) c (w (i,J,K))

/-- Reconstruct a local form from constant coordinates on a display. -/
def constantForm (a : P.Display) (p q : ℕ) :
    (Slot a.dim r p q → ℂ) →ₗ[ℂ] P.Form a.base p q :=
  (frameCoeffs a p q).symm.toLinearMap.comp (constantCoeffs a p q)

theorem vector_apply (a : P.Display) (w : Slot a.dim r p q → ℂ) (i : Fin r) :
    vector w i = ∑ J, ∑ K, w (i,J,K) • ANNS.ChapterIII.Bidegree.monomial J K := by
  classical
  simp [vector, unit, Fintype.sum_prod_type, Finset.sum_apply, Pi.single_apply,
    smul_ite, smul_zero, Finset.sum_ite_eq]


theorem point_constant (a : P.Display) (x : X) (hx : x ∈ a.base)
    (w : Slot a.dim r p q → ℂ) (i : Fin r) :
    Form.point (constantForm a p q w) a x i = vector w i := by
  rw [vector_apply a]
  change Form.point ((frameCoeffs a p q).symm (constantCoeffs a p q w)) a x i = _
  rw [point_formula a p q (constantCoeffs a p q w) hx i]
  apply Finset.sum_congr rfl
  intro J _
  apply Finset.sum_congr rfl
  intro K _
  congr 1
  change (a.domain : Set (H a.dim)).indicator (fun _ ↦ w (i,J,K)) (a.e x) = w (i,J,K)
  exact Set.indicator_of_mem (a.to_domain hx) _

/-- Evaluation of the local constant frame recovers the original coordinates. -/
theorem eval_constant (a : P.Display) (x : X) (hx : x ∈ a.base)
    (w : Slot a.dim r p q → ℂ) : eval a x (constantForm a p q w) = w := by
  funext i
  change coord i (fun j ↦ Form.point (constantForm a p q w) a x j) = w i
  rw [show (fun j ↦ Form.point (constantForm a p q w) a x j) = vector w by
    funext j; exact point_constant a x hx w j]
  exact coord_vector w i


/-- Equal values in one display have equal values in every overlapping display. -/
theorem eval_change_of_eq {T : Opens X} (a b : P.Display) (x : X)
    (ha : x ∈ a.base) (hb : x ∈ b.base) (hu : x ∈ U) (ht : x ∈ T)
    (v : P.Form U p q) (w : P.Form T p q) (he : eval b x v = eval b x w) :
    eval a x v = eval a x w := by
  have hp : (fun j ↦ Form.point v b x j) = (fun j ↦ Form.point w b x j) := by
    rw [← eval_expand b x hb hu v, ← eval_expand b x hb ht w, he]
  have hv : (fun j ↦ Form.point v a x j) = (fun j ↦ Form.point w a x j) := by
    funext i
    rw [Form.point_change v a b ha hb hu i, Form.point_change w a b ha hb ht i]
    apply Finset.sum_congr rfl
    intro j _
    rw [congrFun hp j]
  funext i
  change coord i (fun j ↦ Form.point v a x j) = coord i (fun j ↦ Form.point w a x j)
  rw [hv]

/-- Move constant frame coordinates from `b` to `a`. -/
def transition (a b : P.Display) (x : X) (p q : ℕ) :
    (Slot b.dim r p q → ℂ) →ₗ[ℂ] (Slot a.dim r p q → ℂ) :=
  if x ∈ a.base ∧ x ∈ b.base then (eval a x).comp (constantForm b p q) else 0


/-- The transition is zero outside the overlap. -/
theorem transition_off (a b : P.Display) (x : X) (h : ¬ (x ∈ a.base ∧ x ∈ b.base)) :
    transition a b x p q = 0 := by
  simp [transition, h]

set_option maxHeartbeats 1000000 in
theorem transition_self (a : P.Display) (x : X) (hx : x ∈ a.base) :
    transition a a x p q = LinearMap.id := by
  apply LinearMap.ext
  intro w
  funext i
  simpa [transition, hx] using congrFun (eval_constant a x hx w) i

theorem transition_apply (a b : P.Display) (x : X) (ha : x ∈ a.base) (hb : x ∈ b.base)
    (hu : x ∈ U) (v : P.Form U p q) :
    transition a b x p q (eval b x v) = eval a x v := by
  rw [transition, ite_eq_left (show x ∈ a.base ∧ x ∈ b.base from ⟨ha,hb⟩)]
  change eval a x (constantForm b p q (eval b x v)) = eval a x v
  apply eval_change_of_eq a b x ha hb hb hu
  exact eval_constant b x hb (eval b x v)

set_option maxHeartbeats 1000000 in
theorem transition_comp (a b c : P.Display) (x : X)
    (ha : x ∈ a.base) (hb : x ∈ b.base) (hc : x ∈ c.base) :
    (transition a b x p q).comp (transition b c x p q) = transition a c x p q := by
  apply LinearMap.ext
  intro w
  funext i
  simpa [transition, ha, hb, hc] using
    congrFun (transition_apply a b x ha hb hc (constantForm c p q w)) i

end ComplexGeometry.DolCoordinates
