module

import ComplexGeometry.Surface.Period.Potential.SquarePullback
import ComplexGeometry.Surface.Period.Pointwise.RankOne
public import ComplexGeometry.Surface.Period.Pointwise.Volume
public import ComplexGeometry.Surface.Period.Potential.SquaredNorm
public import TauCeti.Geometry.Manifold.Complex.DdbarForm.Basic

/-!
# The global two-form of local squared norms
-/

@[expose] public noncomputable section

open Complex Module Filter Function Set TopologicalSpace TauCeti
open ComplexGeometry.SurfaceAnalysis.Pointwise
open scoped ContDiff Manifold TauCeti.ComplexManifold Topology

namespace ComplexGeometry.SurfaceAnalysis.Potentials

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "J" => 𝓘(ℝ,E)

set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false

variable {U : M → Opens M}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem SquareData.agree (S : SquareData E U) {i j x : M} (hi : x ∈ U i) (hj : x ∈ U j) :
    ddbarForm E (sqHalf (S.G i)) x = ddbarForm E (sqHalf (S.G j)) x := by
  have hd : mvfderiv 𝓘(ℂ,E) (S.G i) x = mvfderiv 𝓘(ℂ,E) (S.G j) x := by
    set k := S.G j x - S.G i x
    have hh : S.G j =ᶠ[𝓝 x] S.G i + (fun _ : M ↦ k) := by
      filter_upwards [S.jump i j x hi hj] with y hy
      exact (sub_eq_iff_eq_add'.mp hy)
    rw [hh.mvfderiv_eq, mvfderiv_add ((S.holo i x hi).mdifferentiableAt (by simp))
      (mdifferentiableAt_const (I := 𝓘(ℂ,E)) (c := k) (x := x)),mvfderiv_const,add_zero]
  ext v
  have he : v = ![v 0, v 1] := by funext k; fin_cases k <;> rfl
  rw [he,ddbar_sqHalf ((S.holo i x hi).of_le (by simp)),
    ddbar_sqHalf ((S.holo j x hj).of_le (by simp)),hd]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem SquareData.form (S : SquareData E U) (hU : iSup U = ⊤) :
    ∃ σ : RoughForm J M ℝ 2,
      (∀ i x, x ∈ U i → σ x = ddbarForm E (sqHalf (S.G i)) x) ∧
      (∀ a : ℝ, surfaceSquare E (a • σ) = 0) ∧
      (∀ x, Invariant (E:=E) (σ x)) := by
  have cover (x : M) : ∃ i, x ∈ U i := by
    rw [← Opens.mem_iSup, hU]
    trivial
  choose i hi using cover
  let σ : RoughForm J M ℝ 2 := fun x ↦ ddbarForm E (sqHalf (S.G (i x))) x
  refine ⟨σ,fun j x hj ↦ S.agree (hi x) hj,fun a ↦ square_rank_one σ a ?_,?_⟩
  · intro x
    exact ⟨_,fun v w ↦ ddbar_sqHalf ((S.holo (i x) x (hi x)).of_le (by simp)) v w⟩
  · intro x v w
    exact ddbarForm_apply_I_smul _ x v w

end ComplexGeometry.SurfaceAnalysis.Potentials
