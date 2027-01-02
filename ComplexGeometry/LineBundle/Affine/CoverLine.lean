module

public import ComplexGeometry.Topology.Covering.Deck.CoverBranches
public import ComplexGeometry.LineBundle.Basic
public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealUpperAffine
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealAffineCharacter

/-!
# The linear part of an affine system of local coordinates
-/

@[expose] public noncomputable section

open Function Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

namespace RealUpperAffine

theorem contMDiff_act (a : RealUpperAffine) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ a.act := by
  have h : ContDiff ℂ ∞ a.act := by unfold act; fun_prop
  exact h.contMDiff

end RealUpperAffine

namespace CoverBranches

variable {T M G : Type*} [TopologicalSpace T] [TopologicalSpace M]
  [Group G] [MulAction G T] {p : T → M}
  (D : CoverBranches p G) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E M] (ρ : G →* RealUpperAffine)

/-- The line cocycle given by the linear part of an affine action on the branches of a covering. Its
factor from `i` to `j` at `x` is the coefficient `a` of `ρ (D.change i j x)`, where `D.change i j x`
carries the lift in branch `i` to the lift in branch `j`, by `change_smul`. The translation part is
not used here. It is `CoverBranches.offset`. -/
def line : LineCocycle E M M where
  domain := D.domain
  indexAt := id
  mem_domain := D.mem
  factor i j x := (ρ (D.change i j x)).a
  regular i j x hx := by
    apply ContMDiffAt.contMDiffWithinAt
    apply contMDiffAt_const.congr_of_eventuallyEq
    filter_upwards [D.eventually_change hx.1 hx.2] with y hy
    rw [hy]
  self i x hx := by simp [D.change_self hx]
  comp i j k x hi hj hk := by simp [D.change_comp hi hj hk, Complex.ofReal_mul]

def offset (i j x : M) : ℂ := (ρ (D.change i j x)).b

theorem eventually_offset {i j x : M} (hi : x ∈ D.domain i) (hj : x ∈ D.domain j) :
    ∀ᶠ y in 𝓝 x, D.offset ρ i j y = D.offset ρ i j x :=
  (D.eventually_change hi hj).mono fun _ hy ↦ by simp only [offset,hy]

end CoverBranches

end ComplexGeometry
