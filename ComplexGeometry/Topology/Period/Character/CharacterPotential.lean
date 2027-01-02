module

import ComplexGeometry.Topology.Period.Character.CoverCharacter
import ComplexGeometry.Topology.Covering.Deck.UniversalCover
public import ComplexGeometry.Topology.Period.Cocycle.PeriodPotential
import ComplexGeometry.Topology.Period.Extension.PeriodPullback
import ComplexGeometry.Topology.Homology.DegreeOne.HomologySurjection
import ComplexGeometry.Topology.Connectedness.TraceConnected
import ComplexGeometry.Topology.Covering.Quotient.QuotientPullback
import ComplexGeometry.Topology.Period.Cocycle.PeriodBoundary
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD

/-!
# Potentials for arbitrary characters

The deck group of a universal covering can live in a higher universe
than the coefficient group. Reconstructing the period from its local
primitives gives a covering with the discrete coefficient group.
-/

public section

open Function Set

namespace ComplexGeometry

variable {R : Type*} [AddCommGroup R]

variable {X T G : Type*} [TopologicalSpace X] [TopologicalSpace T]
  [Group G] [MulAction G T] {p : T → X} [LocallyPathConnectedSpace X] [PathConnectedSpace X]

/-- A cover with arbitrary group of translations can be replaced by one
whose structure group is the discrete coefficient group. -/
theorem IsCoverPeriod.hasPeriodPotential (hp : IsQuotientCoveringMap p G)
    {u : T → R} {L : FirstHomology X →+ R} (h : IsCoverPeriod hp.isCoveringMap u L)
    (hu : ∀ g : G, ∃ r : R, ∀ t, u (g • t) = r + u t) : HasPeriodPotential L := by
  let U : Set X := univ
  let i : C(U,X) := ⟨Subtype.val,continuous_subtypeVal⟩
  let : LocallyPathConnectedSpace U := isOpen_univ.locallyPathConnectedSpace
  have ht : HasConnectedTrace U :=
    hasConnectedTrace_of_complement isOpen_univ (fun _ h ↦ (h (mem_univ _)).elim)
  let := ht.pathConnected
  let := pullbackCoverAction hp i
  obtain ⟨N,hN,he⟩ := h.pullback hp hu i
  let q := fun z : {z : T × U // p z.1 = i z.2} ↦ z.val.2
  have hq : IsQuotientCoveringMap q G := isQuotientCoveringMap_pullback hp i.continuous
  have hz : LocallyZeroPeriod U N :=
    hN.locallyZero_of_complement hq.surjective isOpen_univ (fun _ h ↦ (h (mem_univ _)).elim)
  obtain ⟨D,b,M,hM,hres⟩ := hN.exists_extension_cocycle hq
    (fun g ↦ ⟨(hu g).choose,fun z ↦ (hu g).choose_spec z.val.1⟩) ht hz
  have hm : HasPeriodPotential M :=
    ⟨D.Total,inferInstance,DiscreteShift R,inferInstance,inferInstance,D.proj,D.quotient,
      D.potential b,hM,fun g ↦ ⟨_,D.potential_smul b g⟩⟩
  have hv : M.comp (FirstHomology.map i) = L.comp (FirstHomology.map i) := by
    rw [show M.comp (FirstHomology.map i) = N from hres]
    obtain ⟨x⟩ := (inferInstance : Nonempty U)
    ext a
    obtain ⟨g,hg⟩ := (isAbelianization_hurewicz x).surjective (Multiplicative.ofAdd a)
    rw [← show (hurewicz x g).toAdd = a from congrArg Multiplicative.toAdd hg,
      AddMonoidHom.comp_apply,hurewicz_map,he]
  have hs : Surjective (FirstHomology.map i) :=
    (FirstHomology.homeomorphEquiv (Homeomorph.Set.univ X)).surjective
  rwa [injective_firstHomology_precomp R hs hv] at hm

theorem hasPeriodPotential_of_simplyConnected_opens
    (h : ∀ x : X, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ IsSimplyConnected U)
    (L : FirstHomology X →+ R) : HasPeriodPotential L := by
  obtain ⟨T,_,_,_,p,hp⟩ := exists_universalCover h
  obtain ⟨u,hL,hu⟩ := exists_potential_of_simplyConnected hp L
  exact hL.hasPeriodPotential hp hu

end ComplexGeometry
