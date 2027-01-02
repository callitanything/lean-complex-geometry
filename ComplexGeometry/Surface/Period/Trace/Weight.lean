module

public import ComplexGeometry.Surface.Period.Trace.Symbol
public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Section
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# The principal symbol is a negative scalar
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

variable {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [TopologicalSpace Y] [ChartedSpace V Y]
  [IsManifold 𝓘(ℝ,V) ∞ Y] [T2Space Y]
local notation "J'" => 𝓘(ℝ,V)
local notation "Fy" => C^∞⟮J', Y; ℝ⟯
local notation "Sec" => Cₛ^∞⟮J'; ℝ, Bundle.Trivial Y ℝ⟯

variable (φ : Diffeomorph 𝓘(ℝ,V) 𝓘(ℝ,E) Y M ∞)

variable {y : Y} (hy : (𝓘(ℝ,V)).IsInteriorPoint y) (ξ : TangentSpace 𝓘(ℝ,V) y →L[ℝ] ℝ)

def weight : ℝ :=
  let l : E →L[ℝ] ℝ := mvfderiv J (pushF φ (covectorLift J' hy ξ)) (φ y)
  gradPair (values v) (φ y) l l

omit [T2Space M] [CompactSpace M] in
theorem weight_pos (hspan : ∀ x, ∀ l : E →ₗ[ℝ] ℝ, (∀ i, l (values v i x) = 0) → l = 0)
    (hne : ξ ≠ 0) : 0 < weight v φ hy ξ := by
  let g : Fy := covectorLift J' hy ξ
  apply gradPair_pos v hspan
  intro he
  have hh : mvfderiv J (pushF φ g) (φ y) = 0 := he
  have hcomp : (⇑(pushF φ g)) ∘ φ = ⇑g := by
    ext z
    change g (φ.symm (φ z)) = g z
    rw [φ.symm_apply_apply]
  have eq := mvfderiv_comp y
    ((pushF φ g).contMDiff.mdifferentiableAt (by simp) (x:=φ y))
    (φ.contMDiff.mdifferentiableAt (by simp) (x:=y))
  rw [hcomp,hh] at eq
  apply hne
  rw [← mvfderiv_covectorLift hy ξ]
  exact eq

omit [T2Space M] [CompactSpace M] in
theorem symbol_eq_smul :
    sectionPrincipalSymbol J' hy (bundledScalar v φ) ξ =
    (-weight v φ hy ξ) • LinearMap.id := by
  refine LinearMap.ext fun a ↦ ?_
  let s : Sec := ⟨fun _ ↦ a,Bundle.Trivial.contMDiff_mk_iff.mpr ⟨contMDiff_id,contMDiff_const⟩⟩
  have h := scalar_symbol v φ hy (covectorLift J' hy ξ) s
  rw [mvfderiv_covectorLift] at h
  exact h

end ComplexGeometry.SurfaceAnalysis.Potentials
