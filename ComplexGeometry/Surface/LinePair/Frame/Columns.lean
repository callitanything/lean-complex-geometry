module

public import ComplexGeometry.Surface.LinePair.Frame.Determinant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The linear equivalence given by the two columns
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

def columns (u v : ℂ × ℂ) (hd : det₂ u v = 1) : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) where
  toFun z := z.1 • u + z.2 • v
  invFun z := (det₂ z v,det₂ u z)
  map_add' z w := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' c z := by simp [smul_add,smul_smul]
  left_inv z := by
    unfold det₂ at hd
    ext <;> simp only [det₂, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,Prod.fst_add,Prod.snd_add]
    · linear_combination z.1 * hd
    · linear_combination z.2 * hd
  right_inv z := by
    unfold det₂ at hd
    ext <;> simp only [det₂, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,Prod.fst_add,Prod.snd_add]
    · linear_combination z.1 * hd
    · linear_combination z.2 * hd

def frameEquiv {x : X} (p q : P L x) (hd : det₂ (val₂ L p) (val₂ L q) = 1) :
    (ℂ × ℂ) ≃L[ℂ] P L x :=
  (columns (val₂ L p) (val₂ L q) hd).toContinuousLinearEquiv

omit [FiniteDimensional ℂ E] [T2Space X] [IsManifold 𝓘(ℂ, E) ∞ X] [CompactSpace X] [ConnectedSpace X] in
theorem frameEquiv_apply {x : X} (p q : P L x) (hd : det₂ (val₂ L p) (val₂ L q) = 1)
    (v : ℂ × ℂ) : frameEquiv L p q hd v = v.1 • p + v.2 • q := rfl

omit [FiniteDimensional ℂ E] [T2Space X] [IsManifold 𝓘(ℂ, E) ∞ X] [CompactSpace X] [ConnectedSpace X] in
theorem frameEquiv_symm {x : X} (p q : P L x) (hd : det₂ (val₂ L p) (val₂ L q) = 1)
    (v : P L x) : (frameEquiv L p q hd).symm v =
      (det₂ (val₂ L v) (val₂ L q),det₂ (val₂ L p) (val₂ L v)) := rfl

end ComplexGeometry.SurfaceAnalysis
