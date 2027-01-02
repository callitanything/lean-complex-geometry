module

import ComplexGeometry.Divisor.Jet.LiftValueQuotient
import ComplexGeometry.Sheaf.Cohomology.Connecting.CorrectedLift
import ComplexGeometry.Fibration.Tube.Section.TubeGerm
public import ComplexGeometry.Sheaf.StructureResolution.PrincipalPartLift
public import ComplexGeometry.Fibration.Residue.PrincipalParts.Sequence
public import ComplexGeometry.Sheaf.StructureResolution.StructureLift

/-!
# The meromorphic quotient determined by local numerators in one presentation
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

local notation "H" => HolomorphicOpen.functor E T

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

local notation "Q" => quotient E X

open LineCocycle

variable {ι : Type*} {L : LineCocycle E T ι} {s : L.sections}
  {P : SheafOfModules.{0} (holomorphicStructureSheaf E T)}
  {b : L.moduleSheaf ⟶ P} {q : ∀ y, moduleStalk (quotient E X) y}
  {t : Sec P V}

/-- One pointwise function works for all the local numerators. In the
coefficient at a zero, any lift on any smaller open may be used. -/
theorem IsLift.exists_quotient (h : IsLift (principalPartsInclusion s) b t q) :
    ∃ m : T → ℂ, ∀ {W : Opens T} (i : W ≤ V) (l : L.sectionsOn W),
      action b W l = rst P i t → ∀ (y : W),
        RepresentsPrincipalPartAt (F := E) (inclusion E X) (projection E X)
          q (Subtype.val : T → X) m (L.coeff s.val (L.indexAt y.val)) (l.val y) y.val := by
  obtain ⟨u,v,hu,hv,w,hw⟩ := h
  refine ⟨liftValue w,fun {W} i l hl y ↦ ?_⟩
  have hg : ambientGerm Q (i y.property)
      (action v V t - action ((H).map (projection E X)) V w) = q y.val.val :=
    hw y.val.val ⟨y.val,i y.property,rfl⟩
  obtain ⟨z,hz,he,hm⟩ := exists_correctedLift hv i y.property l hl hg
  refine ⟨z,hz,he,L.openCoeff l (L.indexAt y.val),
    L.contMDiffAt_openCoeff l y.property (L.mem_domain _),?_,?_⟩
  · intro _
    rw [L.openCoeff_apply,L.self _ _ (L.mem_domain _),one_mul]
  · filter_upwards [hm,W.isOpen.mem_nhds y.property,
      (L.domain (L.indexAt y.val)).isOpen.mem_nhds (L.mem_domain _)] with p hp hW hD
    intro hn
    have hs : s.val p ≠ 0 := (L.coeff_eq_zero_iff s.val hD).not.mp hn
    rw [hp,liftValue_eq_div hu l hW hs]
    have he' := L.openCoeff_apply l (L.indexAt y.val) ⟨p,hW⟩
    rw [he',LineCocycle.coeff,mul_div_mul_left _ _ (L.factor_ne_zero (L.mem_domain p) hD)]

end StructureResolution

end ComplexGeometry
