module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas
public import ANNS.ChapterIII.FormOverlap
public import ANNS.ChapterIII.MetricTransform
public import ANNS.ChapterIII.SmoothFunctionAction

/-!
# Holomorphic functions acting on smooth forms

Smooth forms of type `(p,q)` with values in a bundle are a module over the
holomorphic functions on the same open set, and the Dolbeault operator is linear.
Identities are checked on values at points.
-/

@[expose] public noncomputable section

open TopologicalSpace Set
open scoped ContDiff Manifold Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection

namespace ComplexGeometry.ANNSComparison.FormSheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (ComplexTangent.H r) V)]
variable {P : Presentation A V r} {U T : Opens X} {p q : ℕ}

/-- A function which is holomorphic on `U` is smooth in every display inside `U`. -/
theorem smoothOn_of_good {f : X → ℂ} (hf : ∀ x ∈ U, A.Good f x) : P.SmoothOn U f := fun a _ hz ↦
  ((a.val.analytic hz (hf _ (a.property (a.val.from_domain hz)))).contDiffAt.restrict_scalars
    ℝ).contDiffWithinAt

/-- Values of the product with a smooth function. -/
theorem point_mul {f : X → ℂ} (hf : P.SmoothOn U f) (v : P.Form U p q) (a : P.Display) {x : X}
    (hx : x ∈ a.base) (hu : x ∈ U) (i : Fin r) :
    Form.point (hf.mul v) a x i = f x • Form.point v a x i := by
  let c : P.Inside U := ⟨a.cut U,a.cut_in U⟩
  have hc : x ∈ c.val.base := ⟨hx,hu⟩
  change Bidegree.evaluate c.val.domain (a.e x)
    (scalar _ (hf.read c) * (v.val c i)) = f x • Bidegree.evaluate c.val.domain (a.e x) (v.val c i)
  have h : (hf.read c).val (c.val.e x) = f x :=
    (hf.read_eq c (c.val.to_domain hc)).trans (congrArg f (a.e.left_inv (a.source hx)))
  rw [wedge_scalar,eval_times]
  exact congrArg (· • Bidegree.evaluate c.val.domain (a.e x) (v.val c i)) h

/-- Extend a function on `U` by zero. -/
def extend (f : A.Ring U) : X → ℂ := Atlas.extend f

theorem smoothOn_extend (f : A.Ring U) : P.SmoothOn U (extend f) :=
  smoothOn_of_good fun _ hx ↦ Atlas.extend_good f hx

theorem extend_apply (f : A.Ring U) {x : X} (hx : x ∈ U) : extend f x = f.val ⟨x,hx⟩ :=
  Atlas.extend_eq f ⟨x,hx⟩

/-- Forms on `U` as a module over the holomorphic functions on `U`. -/
instance formModule : Module (A.Ring U) (P.Form U p q) where
  smul f v := (smoothOn_extend f).mul v
  one_smul v := Form.point_ext fun a x hx hu i ↦ by
    refine (point_mul (smoothOn_extend 1) v a hx hu i).trans ?_
    rw [extend_apply 1 hu]
    exact one_smul ℂ _
  mul_smul f g v := Form.point_ext fun a x hx hu i ↦ by
    refine (point_mul (smoothOn_extend (f * g)) v a hx hu i).trans ?_
    refine Eq.trans ?_ (point_mul (smoothOn_extend f) ((smoothOn_extend g).mul v) a hx hu i).symm
    rw [point_mul (smoothOn_extend g) v a hx hu i,extend_apply _ hu,extend_apply _ hu,
      extend_apply _ hu]
    exact mul_smul (f.val _) (g.val _) _
  smul_zero f := Form.point_ext fun a x hx hu i ↦ by
    refine (point_mul (smoothOn_extend f) 0 a hx hu i).trans ?_
    rw [Form.point_zero]
    exact smul_zero _
  smul_add f v w := Form.point_ext fun a x hx hu i ↦ by
    refine (point_mul (smoothOn_extend f) (v + w) a hx hu i).trans ?_
    refine Eq.trans ?_ (Form.point_add ((smoothOn_extend f).mul v) ((smoothOn_extend f).mul w) a x i).symm
    rw [point_mul _ v a hx hu i,point_mul _ w a hx hu i,Form.point_add]
    exact smul_add _ _ _
  add_smul f g v := Form.point_ext fun a x hx hu i ↦ by
    refine (point_mul (smoothOn_extend (f + g)) v a hx hu i).trans ?_
    refine Eq.trans ?_ (Form.point_add ((smoothOn_extend f).mul v) ((smoothOn_extend g).mul v) a x i).symm
    rw [point_mul _ v a hx hu i,point_mul _ v a hx hu i,extend_apply _ hu,extend_apply _ hu,
      extend_apply _ hu]
    exact add_smul (f.val _) (g.val _) _
  zero_smul v := Form.point_ext fun a x hx hu i ↦ by
    refine (point_mul (smoothOn_extend 0) v a hx hu i).trans ?_
    rw [extend_apply 0 hu,Form.point_zero]
    exact zero_smul ℂ _

theorem point_smul (f : A.Ring U) (v : P.Form U p q) (a : P.Display) {x : X}
    (hx : x ∈ a.base) (hu : x ∈ U) (i : Fin r) :
    Form.point (f • v) a x i = f.val ⟨x,hu⟩ • Form.point v a x i := by
  refine (point_mul (smoothOn_extend f) v a hx hu i).trans ?_
  rw [extend_apply f hu]

/-- Restriction of forms is linear over the restriction of functions. -/
theorem restrict_smul (h : T ≤ U) (f : A.Ring U) (v : P.Form U p q) :
    P.restrictForm p q h (f • v) = A.functions.restrict (CategoryTheory.homOfLE h) f • P.restrictForm p q h v := by
  apply Form.point_ext
  intro a x hx ht i
  rw [Form.point_restrict _ _ _ hx ht,point_smul f v a hx (h ht) i]
  refine Eq.trans ?_ (point_smul (A.functions.restrict (CategoryTheory.homOfLE h) f) (P.restrictForm p q h v) a hx ht i).symm
  rw [Form.point_restrict _ _ _ hx ht]
  rfl

/-- The Dolbeault operator is linear over holomorphic functions. -/
theorem dbar_smul (f : A.Ring U) (v : P.Form U p q) :
    P.dbar U p q (f • v) = f • P.dbar U p q v := by
  apply Form.ext
  intro a ha i
  let c : P.Inside U := ⟨a,ha⟩
  let g : Scalar a.domain := (smoothOn_extend (P := P) f).read c
  have hg : AnalyticOnNhd ℂ g.val a.domain := fun z hz ↦
    (a.analytic hz (Atlas.extend_good f (ha (a.from_domain hz)))).congr (ofSmooth_eq _ _ hz).symm
  have hw := partial_wedge .anti (scalar_degree g) (v.val c i)
  rw [anti_scalar hg,zero_mul,zero_add,Nat.zero_add,pow_zero,one_smul] at hw
  exact hw

end ComplexGeometry.ANNSComparison.FormSheaf
