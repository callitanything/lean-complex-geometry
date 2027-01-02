module

import ComplexGeometry.Surface.Divisor.Positive.Rigidity
public import ComplexGeometry.Surface.OneForm.Primitive.LinearCombination
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Manifold.Germ.GermPersistence
import ComplexGeometry.Manifold.OneForm.Holomorphic.Identity
import ComplexGeometry.Surface.OneForm.Primitive.CriticalLocus
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# A form with local primitives cannot vanish along a positive divisor
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

open LineCocycle
variable {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] {ι κ : Type*}
  {d : finrank ℂ E = 2} {K : LineCocycle E X κ} {L : LineCocycle E X ι}

open TopologicalSpace holomorphicGerms
variable {s : L.sections}

/-- A nonzero locally exact holomorphic form cannot vanish along an
effective nef divisor with positive square. The ambient germs are
normalized pointwise. They agree along each thickening because nearby
critical points have the same critical value. -/
theorem vanishing_of_positive (ha : algebraicDimension E X = 2)
    (h : L.IsNefOnCurves d) (hp : 0 < L.intersectionNumber d L)
    (hs : s ≠ 0) (hz : ∃ x, s.val x = 0) {α : holomorphicOneForms E X}
    (hα : HasLocalPrimitives α) (hv : ∀ y, s.val y = 0 → α.val y = 0) :
    α = 0 := by
  choose f hf using hα
  let F : ∀ y : X, holomorphicGerms E y := fun y ↦
    ofFun ((hf y).self_of_nhds.1.sub (contMDiffAt_const (c := f y y)))
  have hF (x : X) (_ : s.val x = 0) :
      ∃ (U : Opens X) (_ : x ∈ U) (u : HolomorphicFunction E U),
        ∀ y (hy : y ∈ U), s.val y = 0 → ofOpen E hy u = F y := by
    have ho := constant_on_critical_near ((hf x).mono fun _ h ↦ h.1)
    obtain ⟨S,hS,hsU,hx⟩ := mem_nhds_iff.mp ((hf x).and ho)
    let U : Opens X := ⟨S,hsU⟩
    let u : HolomorphicFunction E U :=
      ⟨fun y ↦ f x y.val - f x x,fun y ↦ (contMDiffAt_subtype_iff (x := y)).mpr
        ((hS y.property).1.1.sub (contMDiffAt_const (c := f x x)))⟩
    refine ⟨U,hx,u,?_⟩
    intro y hy hsy
    have he : f x y = f x x := (hS hy).2 (((hS hy).1.2).symm.trans (hv y hsy))
    have hx' : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (f x) z ∧
        α.val z = mvfderiv 𝓘(ℂ,E) (f x) z :=
      (U.isOpen.eventually_mem hy).mono fun _ hz ↦ (hS hz).1
    have eq := eventuallyEq_of_mvfderiv_eq (hx'.mono fun _ h ↦ h.1)
      ((hf y).mono fun _ h ↦ h.1) ((hx'.and (hf y)).mono fun _ h ↦ h.1.2.symm.trans h.2.2)
    apply (ofFun_eq_iff (contMDiffAt_extend u hy)
      ((hf y).self_of_nhds.1.sub (contMDiffAt_const (c := f y y)))).mpr
    filter_upwards [eq,U.isOpen.mem_nhds hy] with z hze hz
    exact (extend_apply u hz).trans ((congrArg (f x z - ·) he.symm).trans hze)
  obtain ⟨x,hx⟩ := hz
  have hh := zero_germ_of_positive ha h hp hs F hF hx (by simp [F])
  have h0 := (ofFun_eq_zero_iff
    ((hf x).self_of_nhds.1.sub (contMDiffAt_const (c := f x x)))).mp hh
  have hloc : f x =ᶠ[𝓝 x] (fun _ ↦ f x x) :=
    h0.mono fun _ hy ↦ sub_eq_zero.mp hy
  apply holomorphicOneForms.eq_zero_of_eventuallyEq (x := x)
  filter_upwards [hf x,hloc.eventuallyEq_nhds] with y hy hey
  rw [hy.2]
  exact (show mvfderiv 𝓘(ℂ,E) (f x) y = mvfderiv 𝓘(ℂ,E) (fun _ ↦ f x x) y from
    hey.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ))).trans (mvfderiv_const _)

end ComplexGeometry.SurfaceIndex
