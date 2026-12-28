module

public import ComplexGeometry.LineBundle.Exponential.ExponentiateCech
public import ComplexGeometry.LineBundle.Log.LogHomClass
public import ComplexGeometry.LineBundle.Log.LogTrivial
public import ComplexGeometry.LineBundle.Picard.Basic

/-!
# The exponential class in the Picard group
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}

theorem LineCocycle.LogAtlas.picardClass_eq_of_holomorphicClass_eq
    (u : L.LogAtlas) (v : K.LogAtlas)
    (h : u.holomorphicClass = v.holomorphicClass) :
    L.picardClass = K.picardClass := by
  have hz : (u.hom v).holomorphicClass = 0 := by
    rw [LineCocycle.LogAtlas.holomorphicClass_hom, h, sub_self]
  have ht := (u.hom v).isTrivial_of_holomorphicClass_eq_zero hz
  exact (LineCocycle.picardClass_eq_iff L K).mpr (LineCocycle.isTrivial_homLine_iff.mp ht)

namespace PicardGroup

/-- The holomorphic exponential, normalized using the period of the complex exponential. -/
def exponentialClass (x : holomorphicCohomology E M 1) : PicardGroup E M :=
  (LineCocycle.exists_logAtlas_holomorphicClass x).choose.picardClass

theorem exponentialClass_holomorphicClass (u : L.LogAtlas) :
    exponentialClass u.holomorphicClass = L.picardClass := by
  let v := (LineCocycle.exists_logAtlas_holomorphicClass u.holomorphicClass).choose_spec.choose
  have hv : v.holomorphicClass = u.holomorphicClass :=
    (LineCocycle.exists_logAtlas_holomorphicClass u.holomorphicClass).choose_spec.choose_spec
  exact LineCocycle.LogAtlas.picardClass_eq_of_holomorphicClass_eq v u hv

theorem exponentialClass_sub (x y : holomorphicCohomology E M 1) :
    exponentialClass (x - y) = exponentialClass x / exponentialClass y := by
  obtain ⟨L, u, hu⟩ := LineCocycle.exists_logAtlas_holomorphicClass x
  obtain ⟨K, v, hv⟩ := LineCocycle.exists_logAtlas_holomorphicClass y
  rw [← hu, ← hv, ← LineCocycle.LogAtlas.holomorphicClass_hom,
    exponentialClass_holomorphicClass, exponentialClass_holomorphicClass,
    exponentialClass_holomorphicClass]
  simp [LineCocycle.homLine, LineCocycle.picardClass_tensor,
    LineCocycle.picardClass_dual, div_eq_mul_inv, mul_comm]

theorem exponentialClass_zero :
    exponentialClass (0 : holomorphicCohomology E M 1) = 1 := by
  have h := exponentialClass_sub (0 : holomorphicCohomology E M 1) 0
  simpa using h

theorem exponentialClass_add (x y : holomorphicCohomology E M 1) :
    exponentialClass (x + y) = exponentialClass x * exponentialClass y := by
  have hy := exponentialClass_sub (0 : holomorphicCohomology E M 1) y
  rw [zero_sub, exponentialClass_zero, one_div] at hy
  rw [show x + y = x - (-y) by abel, exponentialClass_sub, hy]
  simp

end PicardGroup

end ComplexGeometry
