module

import ComplexGeometry.Surface.Period.Trace.Cokernel
public import ComplexGeometry.Surface.Period.Trace.Operator
import ComplexGeometry.Surface.Period.Potential.Curvature

/-!
# The maximum principle for the trace operator
-/

@[expose] public noncomputable section

open Complex Module Filter Function Set TopologicalSpace TauCeti
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison

open scoped ContDiff Manifold TauCeti.ComplexManifold Topology

namespace ComplexGeometry.SurfaceAnalysis.Potentials

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "J" => 𝓘(ℝ,E)

set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false

variable {U : M → Opens M} {z w : A (holomorphicAdditiveSheaf E M) U 1}
local notation "C" => 𝓘(ℝ,ℂ)
variable [T2Space M]

variable [CompactSpace M] {ι : Type} [Fintype ι] (e : ι → M → E)

local notation "Smooth" => C^∞⟮J, M; ℝ⟯
variable (v : ι → FieldSection E M)

theorem local_holomorphic_value (h : finrank ℂ E = 2)
    (hspan : ∀ x, ∀ l : E →ₗ[ℝ] ℝ, (∀ i, l (values v i x) = 0) → l = 0)
    (u : Smooth) (h0 : scalarOp v u = 0) (x : M) :
    ∃ f : M → ℂ, (∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ) f y) ∧
      (∀ y, ‖f y‖ = Real.exp (u y)) := by
  obtain ⟨η,hη,hv⟩ := dc_closed v h hspan u h0
  obtain ⟨r,hr,he⟩ := local_exact (η:=η) (x:=x)
    (by filter_upwards with y; exact congrFun hη y)
  let F := pair (-r) (⇑u)
  let g : ℂ → ℂ := fun z ↦ Complex.exp (-I * z)
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  refine ⟨g ∘ F,?_,?_⟩
  · filter_upwards [he] with y hy
    apply MDifferentiableAt.comp y (hg.differentiableAt.mdifferentiableAt)
    refine mdifferentiable_of_zero (smooth_pair (hr.neg y) (u.contMDiff y)) ?_
    ext w
    change defect E (pair (-r) (⇑u)) y w = 0
    rw [defect_pair (r:=-r) (s:=⇑u) (hr.neg y) (u.contMDiff y)]
    have hn : derivReal E (-r) y w = -derivReal E r y w :=
      DFunLike.congr_fun (mvfderiv_neg (I:=J) (g:=r) (x:=y)) w
    rw [hn,← hy w,hv]
    simp
  · intro y
    have heq : (F y).im = u y := rfl
    simp [g,Complex.norm_exp,Complex.mul_re, heq]

theorem const_of_max [PreconnectedSpace M]
    (h : finrank ℂ E = 2)
    (hspan : ∀ x, ∀ l : E →ₗ[ℝ] ℝ, (∀ i, l (values v i x) = 0) → l = 0)
    (u : Smooth) (h0 : scalarOp v u = 0) :
    ∃ c : ℝ, c • (ContMDiffMap.const (1 : ℝ) : Smooth) = u := by
  cases isEmpty_or_nonempty M with
  | inl hem => exact ⟨0, by ext y; exact isEmptyElim y⟩
  | inr hn =>
    obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn (f:=(⇑u)) Set.univ_nonempty u.contMDiff.continuous.continuousOn
    let S := { y | u y = u x }
    have hc : IsClosed S := isClosed_eq u.contMDiff.continuous continuous_const
    have ho : IsOpen S := by
      apply isOpen_iff_mem_nhds.mpr
      intro y hy
      obtain ⟨f,hf,hg⟩ := local_holomorphic_value v h hspan u h0 y
      have hm : IsLocalMax (norm ∘ f) y := by
        filter_upwards with z
        simp only [Function.comp_apply,hg,Real.exp_le_exp]
        rw [show u y = u x from hy]
        exact hx (Set.mem_univ z)
      filter_upwards [Complex.norm_eventually_eq_of_mdifferentiableAt_of_isLocalMax hf hm]
        with z hz
      rw [hg,hg,Real.exp_eq_exp] at hz
      exact hz.trans hy
    have hall : S = Set.univ := (show IsClopen S from ⟨hc,ho⟩).eq_univ ⟨x,rfl⟩
    refine ⟨u x,?_⟩
    ext y
    change u x * 1 = u y
    rw [mul_one]
    exact Eq.symm (show y ∈ S from hall.symm ▸ Set.mem_univ y)

end ComplexGeometry.SurfaceAnalysis.Potentials
