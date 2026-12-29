module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Canonical.SectionModule
public import ComplexGeometry.Sheaf.Comparison.ANNS.Canonical.Determinant
public import ANNS.ChapterIII.HolomorphicOmega
public import ANNS.ChapterIII.DualTransition
public import ANNS.ChapterIII.DeterminantAction

/-!
# A top form in a basis
-/

@[expose] public section

open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory Opposite
noncomputable section

namespace ComplexGeometry.ANNSComparison

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 220000
open HolBundle.Presentation
theorem top_read {A : Atlas M} {r : ℕ} {V : M → Type}
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (Fin r → ℂ) V)]
    (P : HolBundle.Presentation A V r) {i j : P.I} {x : M} (hi : x ∈ P.U i) (hj : x ∈ P.U j)
    (v : ⋀[ℂ]^r (V x)) :
    (Exterior.bundle P r).data.read j x v =
      (P.transition j i x).val.det • (Exterior.bundle P r).data.read i x v := by
  rw [(Exterior.coordinates P r).read_eq (i := j) hj,
      (Exterior.coordinates P r).read_eq (i := i) hi]
  have eq := Exterior.top_change P hj hi (exteriorPower.map r (P.read i x) v)
  have he : (P.write i x).comp (P.read i x) = LinearMap.id := LinearMap.ext (P.write_read hi)
  rw [Exterior.comp (P.read i x), he, exteriorPower.map_id, LinearMap.id_apply] at eq
  exact (congrArg (Exterior.pack r r) eq).trans (map_smul (Exterior.pack r r) _ _)

end ComplexGeometry.ANNSComparison
