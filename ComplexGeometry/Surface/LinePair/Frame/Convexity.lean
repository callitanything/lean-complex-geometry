module

public import ComplexGeometry.Surface.LinePair.Frame.Determinant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar

/-!
# Convex combinations of complementary vectors with determinant one
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology Bundle TauCeti ComplexGeometry Module
open scoped ContDiff Manifold TauCeti.ComplexManifold
open ComplexGeometry.Singular
namespace ComplexGeometry.SurfaceAnalysis
variable {E X : Type} {ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [ConnectedSpace X] (h : finrank ℂ E = 2) (L : LineCocycle E X ι)
attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
attribute [local instance] VectorBundleCore.scalarTowerFiberRestrictScalars
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 320
set_option synthInstance.maxHeartbeats 290000
set_option backward.isDefEq.respectTransparency false

open scoped Bundle Topology
open Filter Set

theorem second_algebra (v : ℂ × ℂ) (hv : v ≠ 0) : ∃ w, det₂ v w = 1 := by
  by_cases h : v.1 = 0
  · have hh : v.2 ≠ 0 := fun hh ↦ hv (Prod.ext h hh)
    exact ⟨(-(v.2)⁻¹,0),by simp [det₂,hh]⟩
  · exact ⟨(0,(v.1)⁻¹),by simp [det₂,h]⟩

theorem det₂_smul_inv {v w : ℂ × ℂ} (h : det₂ v w ≠ 0) :
    det₂ v ((det₂ v w)⁻¹ • w) = 1 := by
  calc
    _ = (det₂ v w)⁻¹ * det₂ v w := by
      simp only [det₂, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    _ = 1 := inv_mul_cancel₀ h

omit [FiniteDimensional ℂ E] [T2Space X] [IsManifold 𝓘(ℂ, E) ∞ X] [CompactSpace X] [ConnectedSpace X] in
theorem second_convex {x : X} (v : P L x) :
    Convex ℝ {w : P L x | det₂ (val₂ L v) (val₂ L w) = 1} := by
  intro u hu w hw a b _ _ hab
  change det₂ (val₂ L v) (val₂ L (a • u + b • w)) = 1
  change det₂ (val₂ L v) (val₂ L u) = 1 at hu
  change det₂ (val₂ L v) (val₂ L w) = 1 at hw
  calc
    _ = a * det₂ (val₂ L v) (val₂ L u) + b * det₂ (val₂ L v) (val₂ L w) := by
      change det₂ (val₂ L v) (a • val₂ L u + b • val₂ L w) = _
      simp only [det₂, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
      ring
    _ = 1 := by rw [hu,hw,mul_one,mul_one,← Complex.ofReal_add,hab,Complex.ofReal_one]

end ComplexGeometry.SurfaceAnalysis
