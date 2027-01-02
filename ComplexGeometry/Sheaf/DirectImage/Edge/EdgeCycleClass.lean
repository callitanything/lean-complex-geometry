module

public import ComplexGeometry.Sheaf.DirectImage.Edge.ImageCycleClass
public import ComplexGeometry.Sheaf.Cohomology.DegreeOne.ModuleFirstEdge
public import ComplexGeometry.Sheaf.Derived.Presentation.FirstBoundaryRows

/-!
# The first edge map on global cycles
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite
open Oka.Grauert Oka.Grauert.Resolution

variable {E F : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace B] [ChartedSpace F B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)}

namespace DirectImage

local notation "σ" => holomorphicStructureMap hp
local notation "P" => holomorphicPushforward hp
local notation "J" => injectiveResolution A

theorem sections_firstEdge (x : moduleCohomology A 1) :
    moduleCohomologyZero (higherDirectImage hp A 1) (moduleFirstEdge hp A x) = edge σ J x :=
  (moduleCohomologyZero (higherDirectImage hp A 1)).apply_symm_apply _

theorem connecting_cohomologyZero (x : moduleCohomology (syz J 1) 0) :
    connecting J (moduleCohomologyZero (syz J 1) x) = moduleCohomologyδ (row_exact J 0) 0 x :=
  congrArg (moduleCohomologyδ (row_exact J 0) 0) ((moduleCohomologyZero (syz J 1)).symm_apply_apply x)

/-- The edge map sends a global class to its image in the quotient of
pushed cycles by boundaries. -/
theorem edge_cycleClass (x : moduleCohomology ((P).obj (syz J 1)) 0) :
    moduleCohomologyEquiv 0 (Cech.iso σ J 1)
      (moduleFirstEdge hp A (cycleClass hp J x)) =
    moduleCohomologyMap 0 (secondRow σ J).g x := by
  obtain ⟨y,rfl⟩ := (modulePushforwardZero hp (syz J 1)).surjective x
  rw [cycleClass_apply]
  apply (moduleCohomologyZero (Cech.H σ J 1)).injective
  have he := edge_connecting σ J (moduleCohomologyZero (syz J 1) y)
  rw [connecting_cohomologyZero] at he
  refine (moduleCohomologyZero_naturality (A := higherDirectImage hp A 1)
    (Cech.iso σ J 1).hom (moduleFirstEdge hp A (moduleCohomologyδ (row_exact J 0) 0 y))).trans ?_
  refine (congrArg (Oka.Transfer.action (Cech.iso σ J 1).hom ⊤)
    (sections_firstEdge hp (A := A) (moduleCohomologyδ (row_exact J 0) 0 y))).trans ?_
  refine he.trans ?_
  symm
  refine (moduleCohomologyZero_naturality (A := (P).obj (syz J 1)) (secondRow σ J).g
    (modulePushforwardZero hp (syz J 1) y)).trans ?_
  exact congrArg (Oka.Transfer.action (secondRow σ J).g ⊤)
    (modulePushforwardZero_apply hp y)

end DirectImage

end ComplexGeometry
