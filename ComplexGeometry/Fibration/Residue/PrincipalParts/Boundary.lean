module

public import ComplexGeometry.Algebra.Homological.Boundary.DerivedBoundary
public import ComplexGeometry.Fibration.Residue.PrincipalParts.Sequence
public import ComplexGeometry.Sheaf.DirectImage.HigherImageSequence
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
import ComplexGeometry.Sheaf.Stalk.StalkExact

/-!
# Classes in the first higher direct image carried by principal parts
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

attribute [local instance] preservesFiniteLimits_holomorphicPushforward

namespace LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable {F : Type*} {D : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace D] [ChartedSpace F D] {j : D → M} (hj : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ j)
  {s : L.sections} (hs : IsDefiningSection s (range j))
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ D]
  (e : E ≃ₗ[ℂ] F × ℂ) (he : Topology.IsClosedEmbedding j)
  (hd : ∀ y, Function.Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) j y))

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  {B : Type} [TopologicalSpace B] [ChartedSpace G B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,G) ∞ p)

namespace IsDefiningSection

/-- The obstruction to lifting a principal part on the hypersurface
to a section over the tube, taken locally on the base. -/
def principalPartsBoundary :
    (holomorphicPushforward hp).obj
      ((holomorphicPushforward hj).obj (L.pullback hj).moduleSheaf) ⟶
      holomorphicFirstDirectImage hp :=
  rightDerivedBoundary (hs.shortExact_principalPartsSequence hj he hd) (holomorphicPushforward hp)

theorem pullbackUnit_comp_principalPartsBoundary :
    (holomorphicPushforward hp).map (L.pullbackUnit hj) ≫
      principalPartsBoundary hj hs he hd hp = 0 :=
  map_comp_rightDerivedBoundary (hs.shortExact_principalPartsSequence hj he hd)
    (holomorphicPushforward hp)

theorem exact_principalPartsBoundary :
    (ShortComplex.mk _ _ (pullbackUnit_comp_principalPartsBoundary hj hs he hd hp)).Exact :=
  map_exact_rightDerivedBoundary (hs.shortExact_principalPartsSequence hj he hd)
    (holomorphicPushforward hp)

theorem exact_stalk_principalPartsBoundary (b : B) :
    Function.Exact (moduleStalkMap b ((holomorphicPushforward hp).map (L.pullbackUnit hj)))
      (moduleStalkMap b (principalPartsBoundary hj hs he hd hp)) :=
  exact_moduleStalkMap b (ShortComplex.mk _ _
    (pullbackUnit_comp_principalPartsBoundary hj hs he hd hp))
    (exact_principalPartsBoundary hj hs he hd hp)

theorem epi_principalPartsBoundary_iff :
    Epi (principalPartsBoundary hj hs he hd hp) ↔
      higherDirectImageMap hp 1 (principalPartsInclusion s) = 0 :=
  epi_rightDerivedBoundary_iff (hs.shortExact_principalPartsSequence hj he hd)
    (holomorphicPushforward hp)

theorem epi_principalPartsBoundary (hz : IsZero (higherDirectImage hp L.moduleSheaf 1)) :
    Epi (principalPartsBoundary hj hs he hd hp) :=
  (epi_principalPartsBoundary_iff hj hs he hd hp).mpr (hz.eq_of_tgt _ _)

end IsDefiningSection

end LineCocycle

end ComplexGeometry
