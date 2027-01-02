module

public import ComplexGeometry.Surface.Period.Pointwise.Trace
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
import ComplexGeometry.Surface.Period.Pointwise.Orientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Wedge products with an anti-invariant form
-/

@[expose] public noncomputable section

open TauCeti Module Bundle Function Complex
open scoped Manifold ContDiff TauCeti.ComplexManifold
open ComplexGeometry.SurfaceAnalysis.Pointwise
namespace ComplexGeometry.SurfaceAnalysis.Twist

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "D" => 𝓘(ℝ,E)
local notation "J₀" => SmoothAlmostComplexStructure.ofComplexManifold E M

open ContinuousAlternatingMap
def Anti (γ : E [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∀ u v : E, γ ![I • u,I • v] = -γ ![u,v]

variable {γ F : E [⋀^Fin 2]→L[ℝ] ℝ}

omit [FiniteDimensional ℂ E] in
theorem Anti.mixed (h : Anti γ) (u v : E) :
    γ ![I • u,v] = γ ![u,I • v] := by
  have a := h (I • u) v
  rw [smul_smul,I_mul_I,neg_one_smul] at a
  change firstSlot γ (I • v) (-u) = _ at a
  rw [map_neg] at a
  exact (neg_inj.mp a).symm

omit [FiniteDimensional ℂ E] in
theorem Anti.diag (h : Anti γ) (u : E) :
    γ ![u,I • u] = 0 := by
  have a := h.mixed u u
  rw [apply_vecCons_swap] at a
  linarith

theorem Anti.wedge_eq (h : Anti γ) (hf : Invariant F) (d : finrank ℂ E = 2) :
    F.wedge γ = 0 := by
  let b := Module.finBasisOfFinrankEq ℂ E d
  apply (map_basis_eq_zero_iff _ (realBasis b)).mp
  rw [realBasis_apply, wedge_def, pairedWedge_mul_apply_two_two,
    h.diag, h.diag, hf (b 0) (b 1), h (b 0) (b 1), hf.mixed, h.mixed]
  ring

def AntiForm (γ : SmoothForm D M ℝ 2) : Prop := ∀ x, Anti (E:=E) (γ.val x)

theorem wedge_anti (d : finrank ℂ E = 2) {F γ : SmoothForm D M ℝ 2}
    (hf : ∀ x, Invariant (E:=E) (F.val x)) (hg : AntiForm γ) :
    SmoothForm.wedge F γ = 0 := by
  apply Subtype.ext
  funext x
  rw [SmoothForm.coe_wedge,RoughForm.wedge_def,RoughForm.wedgeWith_apply']
  have a := (hg x).wedge_eq (hf x) d
  rw [wedge_def] at a
  exact a

theorem rotate_cross (d : finrank ℂ E = 2) {γ : SmoothForm D M ℝ 2}
    (hg : AntiForm γ) (a b : SmoothForm D M ℝ 1) :
    SmoothForm.wedge (SmoothForm.wedge ((J₀).covectorComplexStructure a) b) γ =
    SmoothForm.wedge (SmoothForm.wedge a ((J₀).covectorComplexStructure b)) γ := by
  have h (t s : SmoothForm D M ℝ 2) : SmoothForm.wedge (t - s) γ =
      SmoothForm.wedge t γ - SmoothForm.wedge s γ := by rw [map_sub,LinearMap.sub_apply]
  rw [← sub_eq_zero, ← h]
  refine wedge_anti d ?_ hg
  intro x u v
  have we (p q : SmoothForm D M ℝ 1) (w z : E) :
      (SmoothForm.wedge p q).val x ![w,z] =
        p.val x ![w] * q.val x ![z] - p.val x ![z] * q.val x ![w] :=
    SmoothForm.wedge_apply_one_one p q x w z
  have re (p : SmoothForm D M ℝ 1) (v : E) :
      ((J₀).covectorComplexStructure p).val x ![v] = - p.val x ![I • v] := by
    have hh := SmoothAlmostComplexStructure.covectorComplexStructure_apply_vec J₀ p x v
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply] at hh
    exact hh
  have eh (p : SmoothForm D M ℝ 1) (v : E) : p.val x ![-v] = -p.val x ![v] := by
    have a := (p.val x).toAlternatingMap.map_vecCons_smul ![] (-1 : ℝ) v
    rw [neg_one_smul,neg_one_smul] at a
    exact a
  simp only [Submodule.coe_sub,Pi.sub_apply,sub_apply]
  erw [we _ _ (I • u) (I • v),we _ _ (I • u) (I • v),we _ _ u v,we _ _ u v]
  erw [re,re,re,re,re,re,re,re]
  simp only [smul_smul,I_mul_I,neg_one_smul]
  erw [eh,eh,eh,eh]
  ring

end ComplexGeometry.SurfaceAnalysis.Twist
