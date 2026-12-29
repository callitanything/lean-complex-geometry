module

public import ComplexGeometry.Sheaf.Duality.Groups.Sections
public import ANNS.ChapterIII.ExcessDolbeault
public import ANNS.ChapterIII.SerreMetricExistence
public import ANNS.ChapterIII.SerreSheafDuality

/-!
# Dimensions of complementary cohomology groups in finite coordinates
-/

@[expose] public section

open ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory Opposite
open scoped ContDiff Manifold
open ComplexGeometry.ANNSComparison
noncomputable section
namespace ComplexGeometry.SerreDuality

set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable {ι : Type*} (L : LineCocycle E M ι)
open Module LineCocycle

variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
variable [T2Space M] [CompactSpace M]
set_option Elab.async false
set_option maxHeartbeats 2200000

theorem comparison_abstract
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : Atlas X} {F : SheafOfModules.{0} A.scalarSheaf} {r : ℕ}
    {B : HolBundle.Object A r} (b : A.Pure n)
    (u : F ≅ B.sheaf) {q l : ℕ} (h : q+l = n) :
    finrank ℂ (Serre.Group A F q) = finrank ℂ (Serre.Group A (Serre.twist b F) l) :=
  strongFinrank (Serre.induced u (Tangent.Hermitian.choose b) h) (Serre.finite_pair b u q l).2

theorem exceeds_abstract
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : Atlas X} {F : SheafOfModules.{0} A.scalarSheaf} {r : ℕ}
    {B : HolBundle.Object A r} (b : A.Pure n)
    (u : F ≅ B.sheaf) {q : ℕ} (h : n < q) :
    Subsingleton (Serre.Group A F q) := by
  have := HolBundle.Presentation.Hodge.dol_excess (P:=B.data) (p:=0) (q:=q) b (Or.inr h)
  exact (Serre.ordinary b u q).symm.injective.subsingleton

end ComplexGeometry.SerreDuality
