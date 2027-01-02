module

public import ComplexGeometry.Sheaf.InverseImage.Germ.AmbientGerm
public import ComplexGeometry.Sheaf.Stalk.StalkEvaluationExtension
public import ComplexGeometry.Sheaf.Open.Structure.HolomorphicOpenUnit
public import ComplexGeometry.Sheaf.StructureResolution.Basic

/-!
# Pointwise values in the ambient injective presentation
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality
open HolomorphicOpen

namespace StructureResolution

variable {X : Type} [TopologicalSpace X] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  {T : Opens X} {V W : Opens T} {x : T}

local notation "H" => HolomorphicOpen.functor E T

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

local notation "J" => middle E X

/-- Evaluate a section in the ambient injective sheaf pointwise. The
function is used on the given open without a regularity assumption. -/
def liftValue (w : Sec ((H).obj J) V) (y : T) : ℂ :=
  stalkEvaluationExtension (inclusion E X) y.val
    (sectionFamily (middle E X) (U := up T V) w y.val)

theorem liftValue_eq (w : Sec ((H).obj J) V) (hx : x ∈ V) :
    liftValue w x =
      stalkEvaluationExtension (inclusion E X) x.val (ambientGerm J hx w) := by
  rw [ambientGerm_eq_family]
  rfl

theorem liftValue_restrict (i : W ≤ V) (w : Sec ((H).obj J) V) (hx : x ∈ W) :
    liftValue (rst ((H).obj J) i w) x = liftValue w x := by
  rw [liftValue_eq _ hx, ambientGerm_res, ← liftValue_eq]

theorem liftValue_sub (w w' : Sec ((H).obj J) V) (hx : x ∈ V) :
    liftValue (w - w') x = liftValue w x - liftValue w' x := by
  rw [liftValue_eq _ hx, liftValue_eq w hx, liftValue_eq w' hx,map_sub,map_sub]

theorem liftValue_inclusion (g : HolomorphicFunction E V) (hx : x ∈ V) :
    liftValue (V := V) (action ((unitIso E T).inv ≫ (H).map (inclusion E X)) V g) x =
      g ⟨x,hx⟩ := by
  let g' : HolomorphicFunction E (up T V) := action (unitIso E T).inv V g
  rw [liftValue_eq _ hx]
  exact (stalkEvaluationExtension_germ (inclusion E X)
    (show x.val ∈ up T V from ⟨x,hx,rfl⟩) g').trans
    (unitIso_inv_apply E T V g ⟨x.val,⟨x,hx,rfl⟩⟩)

end StructureResolution

end ComplexGeometry
