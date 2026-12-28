module

public import ComplexGeometry.Sheaf.Function.Structure
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Local frames of modules over the holomorphic structure sheaf

A section is a frame if multiplication by it is bijective on every
smaller open. The coefficient and restriction maps use holomorphic
functions as scalars.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))

namespace HolomorphicModule

/-- Sections with the holomorphic functions on the open as scalar ring. -/
def onOpen (U : Opens X) : ModuleCat.{0} (HolomorphicFunction E U) :=
  N.val.obj (op U)

variable {U V W : Opens X}

/-- Restriction as a semilinear map. -/
def restrict (i : U ≤ V) : onOpen N V →ₛₗ[holomorphicRestrict (E := E) i] onOpen N U where
  toFun s := N.val.map (homOfLE i).op s
  map_add' s t := (N.val.map (homOfLE i).op).hom.map_add s t
  map_smul' g s := N.val.map_smul (homOfLE i).op g s

@[simp] theorem restrict_self (s : onOpen N U) : restrict N le_rfl s = s :=
  N.val.map_id_apply _ s

@[simp] theorem restrict_restrict (i : U ≤ V) (j : V ≤ W) (s : onOpen N W) :
    restrict N i (restrict N j s) = restrict N (i.trans j) s :=
  (N.val.map_comp_apply (homOfLE j).op (homOfLE i).op s).symm

theorem existsUnique_gluing {ι : Type*} (D : ι → Opens X) (h : ∀ i, D i ≤ U)
    (hc : U ≤ iSup D) (s : ∀ i, onOpen N (D i))
    (hs : ∀ i j, restrict N (inf_le_left : D i ⊓ D j ≤ D i) (s i) =
      restrict N (inf_le_right : D i ⊓ D j ≤ D j) (s j)) :
    ∃! t : onOpen N U, ∀ i, restrict N (h i) t = s i := by
  let T : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X) := (SheafOfModules.toSheaf _).obj N
  let a : ∀ i, T.obj.obj (op (D i)) := fun i ↦ s i
  have ha : TopCat.Presheaf.IsCompatible T.obj D a := by
    intro i j
    exact hs i j
  exact T.existsUnique_gluing' D U (fun i ↦ homOfLE (h i)) hc a ha

theorem eq_of_locally_eq {ι : Type*} (D : ι → Opens X) (h : ∀ i, D i ≤ U)
    (hc : U ≤ iSup D) {s t : onOpen N U}
    (he : ∀ i, restrict N (h i) s = restrict N (h i) t) : s = t := by
  let T : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X) := (SheafOfModules.toSheaf _).obj N
  exact T.eq_of_locally_eq' D U (fun i ↦ homOfLE (h i)) hc s t he

/-- A trivialization with a specified generator. -/
def IsFrame (s : onOpen N U) : Prop :=
  ∀ ⦃V : Opens X⦄ (i : V ≤ U),
    Bijective (fun f : HolomorphicFunction E V ↦ f • restrict N i s)

variable {N} {s : onOpen N U}

theorem IsFrame.restrict (hs : IsFrame N s) (i : V ≤ U) :
    IsFrame N (restrict N i s) := by
  intro W j
  simp only [restrict_restrict]
  exact hs (j.trans i)

end HolomorphicModule

end ComplexGeometry
