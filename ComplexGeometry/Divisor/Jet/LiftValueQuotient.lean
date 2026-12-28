module

public import ComplexGeometry.Sheaf.StructureResolution.StructureLiftValue
public import ComplexGeometry.Fibration.Residue.PrincipalParts.Sequence
public import ComplexGeometry.LineBundle.Section.Identity

/-!
# Evaluation of a numerator off its divisor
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

open LineCocycle

variable {ι : Type*} {L : LineCocycle E T ι} {s : L.sections}
  {u : L.moduleSheaf ⟶ (HolomorphicOpen.functor E T).obj (middle E X)}
  (hu : principalPartsInclusion s ≫ u =
    (unitIso E T).inv ≫ (HolomorphicOpen.functor E T).map (inclusion E X))

include hu in
/-- Away from the divisor the comparison evaluates to division by its equation. -/
theorem liftValue_eq_div (v : L.sectionsOn V) (hx : x ∈ V) (hs : s.val x ≠ 0) :
    liftValue (V := V) (action u V v) x = v.val ⟨x,hx⟩ / s.val x := by
  let W : Opens T := V ⊓ ⟨_,L.isOpen_nonzero s⟩
  let i : W ≤ V := inf_le_left
  have hw : x ∈ W := ⟨hx,hs⟩
  have hn (y : W) : (L.toOpen W s).val y ≠ 0 := y.property.2
  let g := ((L.restrict W).frameEquiv (L.toOpen W s) hn).symm (L.restrictSections i v)
  have he : action (principalPartsInclusion s) W g = rst L.moduleSheaf i v := by
    change (_ : L.sectionsOn W) = L.restrictSections i v
    apply Subtype.ext
    funext y
    erw [principalPartsInclusion_apply]
    change s.val y.val * ((L.restrictSections i v).val y / s.val y.val) = _
    exact mul_div_cancel₀ _ (hn y)
  rw [← liftValue_restrict i _ hw]
  have ha : rst ((H).obj J) i (action u V v) =
      action ((unitIso E T).inv ≫ (H).map (inclusion E X)) W g := by
    rw [← hu]
    exact (action_res u i v).symm.trans (congrArg (action u W) he.symm)
  rw [ha]
  exact liftValue_inclusion g hw

end StructureResolution

end ComplexGeometry
