module

import ComplexGeometry.Sheaf.ClosedImmersion.CurveLiftQuotient
import ComplexGeometry.Sheaf.ClosedImmersion.ClosedImmersionUnit
public import ComplexGeometry.Fibration.Residue.PrincipalParts.Sequence
public import ComplexGeometry.Fibration.Residue.Sum.PrincipalPartDifferential
public import ComplexGeometry.Sheaf.StructureResolution.StructureLift
import ComplexGeometry.Fibration.Tube.Filling.TubeFrame

/-!
# Numerator values of a restricted principal part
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
  {T : Opens X} {V : Opens T}

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

open LineCocycle

variable {ι : Type*} {L : LineCocycle E T ι} {s : L.sections}
  {q : ∀ y, moduleStalk (quotient E X) y}
  {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C]
  {k : C → T} (hk : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ k)
  {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  {j : D → T} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hs : IsDefiningSection s (range j))
  (he : Topology.IsClosedEmbedding j)
  (hd : ∀ y, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  (t : (L.pullback hj).sectionsOn (fiberTube hj.continuous V))

include hs he hd in
/-- Restrict the comparison to any curve contained in the open. At a
point on the divisor the numerator is the given principal part. -/
theorem IsLift.exists_numerator (hV : ∀ z, k z ∈ V)
    (h : IsLift (principalPartsInclusion s) (L.pullbackUnit hj) (V := V) t q) :
    ∃ a : C → ℂ,
      (∀ (z : C) (y : fiberTube hj.continuous V), k z = j y.val → a z = t.val y) ∧
      RepresentsPrincipalParts (inclusion E X) (projection E X) q (Subtype.val ∘ k)
        (L.pullbackSections hk s) a := by
  let j' := fun y : fiberTube hj.continuous V ↦ j y.val
  have hi : Function.Injective j' := he.injective.comp Subtype.val_injective
  let a := Function.extend j' t.val 0 ∘ k
  have ha (z : C) (y : fiberTube hj.continuous V) (hz : k z = j y.val) : a z = t.val y := by
    rw [show a z = Function.extend j' t.val 0 (k z) from rfl,hz]
    exact hi.extend_apply _ _ y
  refine ⟨a,ha,h.representsPrincipalParts hk (L.epi_pullbackUnit hj he hd) hV a ?_⟩
  intro z hz W i hw l hl
  obtain ⟨y,hy⟩ := (hs.zero_iff _).mp hz
  have hW : j y ∈ W := hy.symm ▸ hw
  let y' : fiberTube hj.continuous W := ⟨y,hW⟩
  have heq : L.pullbackOn hj W l =
      (L.pullback hj).restrictSections (fiberTube_mono hj.continuous i) t :=
    (L.pullbackUnit_app hj l).symm.trans hl
  have hval := congrFun (congrArg Subtype.val heq) y'
  rw [pullbackOn_apply,restrictSections_apply] at hval
  have hx : tubeProjection hj.continuous W y' = (⟨k z,hw⟩ : W) := Subtype.ext hy
  rw [hx] at hval
  exact hval.trans (ha z _ hy.symm).symm

end StructureResolution

end ComplexGeometry
