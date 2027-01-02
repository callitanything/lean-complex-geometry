module

public import ComplexGeometry.Sheaf.Comparison.ANNS.InternalHom.DualLine
public import ComplexGeometry.Sheaf.Comparison.ANNS.Canonical.CanonicalLine
public import ComplexGeometry.Sheaf.Comparison.ANNS.LineBundles

/-!
# The dualizing twist as a bundle of linear maps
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

open ANNS.ChapterII.Ringed
open scoped Topology
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι κ : Type*} (L : LineCocycle E M ι) (K : LineCocycle E M κ)
namespace SheafMatch

variable {U V W : Opens M}

/-- Identify the dual of a line tensored with top forms with homomorphisms into the canonical line. -/
def twistIso :
    (Modules.tensor (X := (coordinateAtlas E M e).object.space.toRingedSpace)
      (InternalHom.dual (changeBase E M e L.moduleSheaf))).obj
      (Tangent.omega (ComplexGeometry.ANNSComparison.pure E M e) n) ≅
      changeBase E M e (L.homLine (canonicalLine E M)).moduleSheaf :=
  (InternalHom.proposition_3_108_tensor (rankOne E M e L).finite).app _ ≪≫
    (InternalHom.functor (X := (coordinateAtlas E M e).object.space.toRingedSpace)
      (changeBase E M e L.moduleSheaf)).mapIso (canonicalIso E M e) ≪≫
    (iso E M e L (canonicalLine E M)).symm

end SheafMatch

end ComplexGeometry.ANNSComparison
