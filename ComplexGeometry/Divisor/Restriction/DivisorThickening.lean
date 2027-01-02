module

public import ComplexGeometry.Divisor.Structure.DivisorAdditionSequence
public import ComplexGeometry.Divisor.Structure.DivisorModuleIso

/-!
# Successive multiples of an effective divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits

namespace LineCocycle

variable {E ι μ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι}
  (s : L.sections) (N : LineCocycle E M μ) (r : ℕ)

def powerSuccLineIso (L : LineCocycle E M ι) (r : ℕ) :
    (L.tensor (L.power r)).Iso (L.power (↑(r+1 : ℕ))) :=
  isoOfFactorEq _ _ (by
    intro x
    filter_upwards [] with y
    change L.factor _ _ _ * L.factor _ _ _ ^ (r : ℤ) = L.factor _ _ _ ^ (↑(r+1 : ℕ) : ℤ)
    rw [zpow_natCast,zpow_natCast,pow_succ']
    rfl)

theorem powerSuccLineIso_sections :
    (powerSuccLineIso L r).sectionsEquiv (L.tensorSections _ s (L.powSection s r)) =
      L.powSection s (r+1) := by
  apply Subtype.ext
  funext x
  rw [Iso.sectionsEquiv_apply,tensorSections_apply,powSection_apply,powSection_apply,pow_succ']
  exact one_mul _

/-- The first term restricts the line twisted by minus the preceding
multiple to just one copy of the divisor. -/
def divisorThickeningSequence : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M)) :=
  replaceMiddle (divisorAdditionSequence s (L.powSection s r) N)
    (divisorModuleIsoOfEquation _ (powerSuccLineIso_sections s r) N)

theorem shortExact_divisorThickeningSequence (hs : Dense {x | s.val x ≠ 0}) :
    (divisorThickeningSequence s N r).ShortExact := by
  have hd : Dense {x | (L.powSection s r).val x ≠ 0} := hs.mono fun _ hx ↦ pow_ne_zero _ hx
  exact shortExact_replaceMiddle (shortExact_divisorAdditionSequence _ _ _ hd) _

def divisorModulePowerOneIso :
    divisorModule (L.powSection s 1) N ≅ divisorModule s N := by
  let e : (L.power (↑(1 : ℕ))).Iso L := isoOfFactorEq _ _ (by
    intro x
    filter_upwards [] with y
    simp [power])
  refine divisorModuleIsoOfEquation e ?_ N
  apply Subtype.ext
  funext x
  rw [Iso.sectionsEquiv_apply,powSection_apply,pow_one]
  exact one_mul _

end LineCocycle

end ComplexGeometry
