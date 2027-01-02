module

import ComplexGeometry.Surface.LinePair.Equation.Wedge
public import ComplexGeometry.Surface.LinePair.Equation.Projection
import ComplexGeometry.Surface.LinePair.Equation.Product
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import ComplexGeometry.Surface.LinePair.Equation.Scalars

/-!
# Finite sums and locality of the projection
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

open Filter Set ComplexGeometry.SurfaceAnalysis.Potentials SmoothForm
open scoped Topology
local notation "Zf" => C^∞⟮D, M; 𝓘(ℝ,ℂ), ℂ⟯
local notation "L1" => SmoothForm D M ℝ 1
local notation "L2" => SmoothForm D M ℝ 2
local notation "R" => SmoothAlmostComplexStructure.covectorComplexStructure J₀

omit [FiniteDimensional ℂ E] in
theorem act_add (f g : Zf) (a : L1) : act (f+g) a = act f a + act g a := by
  apply vec_one
  intro x v
  simp only [Submodule.coe_add,Pi.add_apply,add_apply]
  erw [act_apply,act_apply,act_apply]
  change a.val x ![v] * (f x + g x).re - a.val x ![I • v] * (f x + g x).im = _
  simp only [add_re,add_im]
  ring

omit [FiniteDimensional ℂ E] in
theorem act_add_right (f : Zf) (a b : L1) :
    act f (a+b) = act f a + act f b := by
  simp only [act,map_add,LinearMap.add_apply]
  abel

omit [FiniteDimensional ℂ E] in
theorem act_neg_right (f : Zf) (a : L1) : act f (-a) = -act f a := by
  simp only [act,map_neg,LinearMap.neg_apply]
  abel

omit [FiniteDimensional ℂ E] in
theorem act_comm (f g : Zf) (a : L1) : act f (act g a) = act g (act f a) := by
  rw [← act_mul,mul_comm,act_mul]

omit [FiniteDimensional ℂ E] in
theorem act_one (a : L1) : act 1 a = a := by
  apply vec_one
  intro x v
  rw [act_apply]
  change a.val x ![v] * (1:ℂ).re - a.val x ![I • v] * (1:ℂ).im = _
  simp

omit [FiniteDimensional ℂ E] in
theorem act_zero (a : L1) : act 0 a = 0 := by
  apply vec_one
  intro x v
  rw [act_apply]
  change a.val x ![v] * (0:ℂ).re - a.val x ![I • v] * (0:ℂ).im = 0
  simp

omit [FiniteDimensional ℂ E] in
theorem δ_sum {ι : Type} [Fintype ι] (f : ι → Zf) : δ (∑ i, f i) = ∑ i, δ (f i) := by
  let F : Zf →+ L1 := ⟨⟨δ, show δ (0:Zf) = 0 from δ_const 0⟩,δ_add⟩
  exact map_sum F f Finset.univ

omit [FiniteDimensional ℂ E] in
theorem act_sum {ι : Type} [Fintype ι] (f : ι → Zf) (a : L1) :
    act (∑ i, f i) a = ∑ i, act (f i) a := by
  let F : Zf →+ L1 := ⟨⟨fun f ↦ act f a,act_zero a⟩,fun u v ↦ act_add u v a⟩
  exact map_sum F f Finset.univ

omit [FiniteDimensional ℂ E] in
theorem act_sum_right {ι : Type} [Fintype ι] (f : Zf) (a : ι → L1) :
    act f (∑ i, a i) = ∑ i, act f (a i) := by
  let F : L1 →+ L1 := ⟨⟨act f,act_zero_right f⟩,act_add_right f⟩
  exact map_sum F a Finset.univ

omit [FiniteDimensional ℂ E] in
theorem act_congr {f g : Zf} {a b : L1} {x : M} (hf : f x = g x) (ha : a.val x = b.val x) :
    (act f a).val x = (act g b).val x := by
  ext v
  rw [show v = ![v 0] by ext j; fin_cases j; rfl]
  erw [act_apply,act_apply,hf,ha]

omit [FiniteDimensional ℂ E] in
theorem wedge_congr {k l : ℕ} {a b : SmoothForm D M ℝ k}
    {c d : SmoothForm D M ℝ l} {x : M} (ha : a.val x = b.val x) (hb : c.val x = d.val x) :
    (wedge a c).val x = (wedge b d).val x := by
  simp only [coe_wedge,RoughForm.wedge_def,RoughForm.wedgeWith_apply',ha,hb]

omit [FiniteDimensional ℂ E] in
theorem form_sum {k : ℕ} {ι : Type} [Fintype ι] (a : ι → SmoothForm D M ℝ k) (x : M) :
    (∑ i, a i).val x = ∑ i, (a i).val x := by
  rw [Submodule.coe_sum,Finset.sum_apply]

end ComplexGeometry.SurfaceAnalysis.Twist
