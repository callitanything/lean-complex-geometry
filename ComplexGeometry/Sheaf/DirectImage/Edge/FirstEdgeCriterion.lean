module

public import ComplexGeometry.Sheaf.DirectImage.Edge.FirstEdge
public import ComplexGeometry.Sheaf.Cohomology.Connecting.BoundaryAcyclic
public import ComplexGeometry.Sheaf.Cohomology.Connecting.GlobalBoundaries

/-!
# Low-degree criteria for the edge homomorphism
-/

public section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Oka.Grauert.Serre Resolution
open scoped Topology

namespace ComplexGeometry

namespace DirectImage

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
  {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
  {f : TopCat.of X ⟶ TopCat.of Y}
  (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
  {M : SheafOfModules.{0} R} (J : InjectiveResolution M)

/-- The degree-one edge map is injective if the base contributes no degree-one classes. -/
theorem edge_injective (h₁ : Subsingleton ((under (push σ M)).H 1)) :
    Function.Injective (edge σ J) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := connecting_surjective J x
  have hy : pointClass σ J 1 y = 0 := by
    rw [← edge_connecting, hx, map_zero]
  have hb := boundary_of_pointClass_eq_zero σ J h₁ hy
  exact (delta_zero J 0 y).mpr hb

/-- The degree-one edge map is onto if the obstruction group in degree two vanishes. -/
theorem edge_surjective (h₂ : Subsingleton ((under (push σ M)).H 2)) :
    Function.Surjective (edge σ J) := by
  intro z
  obtain ⟨x, hx⟩ := pointClass_surjective σ J h₂ (action (Cech.iso σ J 1).hom ⊤ z)
  refine ⟨connecting J x, ?_⟩
  have hi : Function.Injective (action (Cech.iso σ J 1).hom ⊤) := by
    intro u v huv
    have hb (w : Sec (((direct σ).rightDerived 1).obj M) ⊤) :
        action (Cech.iso σ J 1).inv ⊤ (action (Cech.iso σ J 1).hom ⊤ w) = w := by
      rw [action_comp, (Cech.iso σ J 1).hom_inv_id]
      rfl
    exact (hb u).symm.trans ((congrArg _ huv).trans (hb v))
  apply hi
  rw [edge_connecting, hx]

end DirectImage

end ComplexGeometry
