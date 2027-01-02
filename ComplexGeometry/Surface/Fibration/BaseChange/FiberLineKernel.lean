module

public import ComplexGeometry.Surface.Fibration.BaseChange.FiberLineRestriction
public import ComplexGeometry.Sheaf.Module.Local.ModuleFiber
import ComplexGeometry.Fibration.Parameter.FiberParameterGerm
import ComplexGeometry.Sheaf.Module.Local.StalkNakayama
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The specialization kernel and vanishing at one fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits LineCocycle

variable {E X B : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B) (K : LineCocycle E X ι)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

local notation "s" => fiberDivisorSection hp b

variable (hd : Dense {x | (fiberDivisorSection hp b).val x ≠ 0})

open holomorphicGerms

include hd in
theorem ker_fiberLineRestriction (q : ℕ) :
    LinearMap.ker (fiberLineRestriction hp b K q) =
      moduleFiberKernel (higherDirectImage hp K.moduleSheaf q) b := by
  have hb := CurveDivisor.mem_domain (CurveDivisor.point b) b
  ext v
  rw [LinearMap.mem_ker, mem_moduleFiberKernel_iff, ← ofOpen_fiberParameter b le_rfl hb]
  exact fiberLineRestriction_eq_zero_iff hp b K hd le_rfl hb q v

variable [T2Space X] (hpr : IsProperMap p)

include hd hpr in
/-- Vanishing on one Cartier fiber forces vanishing of the corresponding
stalk of the higher direct image, in arbitrary dimension and degree. -/
theorem subsingleton_imageStalk_of_subsingleton_fiberLine (q : ℕ)
    (hz : Subsingleton (moduleCohomology (divisorModule s K) q)) :
    Subsingleton (moduleStalk (higherDirectImage hp K.moduleSheaf q) b) := by
  have hf := (K.isCoherent.higherDirectImage hp hpr q).isFiniteType
  have hb := CurveDivisor.mem_domain (CurveDivisor.point b) b
  apply subsingleton_moduleStalk_of_surjective_smul hf hb (fiberParameter b le_rfl)
    (fiberParameter_zero b le_rfl hb)
  intro v
  exact (fiberLineRestriction_eq_zero_iff hp b K hd le_rfl hb q v).mp (hz.elim _ _)

end ComplexGeometry
