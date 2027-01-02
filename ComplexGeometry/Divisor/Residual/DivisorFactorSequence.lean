module

public import ComplexGeometry.Divisor.Structure.DivisorAdditionSequence
public import ComplexGeometry.Divisor.Structure.DivisorModuleIso

/-!
# Restriction from a divisor to a residual divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits

namespace LineCocycle

variable {E ι κ μ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  (A : LineCocycle E M μ)
  {s : L.sections} {t : K.sections}
  {f : L.Hom K} (he : f.mapSections s = t)

include he in
theorem tensorHomIso_equation :
    (L.tensorHomIso K).sectionsEquiv (L.tensorSections _ s f) = t := by
  rw [← he]
  apply Subtype.ext
  funext x
  rw [Iso.sectionsEquiv_apply,tensorHomIso_apply,tensorSections_apply,
    Hom.mapSections_apply,one_mul,mul_comm]

/-- The middle module is written with its original defining equation. -/
def divisorFactorSequence : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M)) :=
  replaceMiddle (divisorAdditionSequence s f A)
    (divisorModuleIsoOfEquation _ (tensorHomIso_equation he) A)

theorem shortExact_divisorFactorSequence (hd : Dense {x | t.val x ≠ 0}) :
    (divisorFactorSequence A he).ShortExact := by
  have hf : Dense {x | f.val x ≠ 0} := by
    apply hd.mono
    intro x hx
    change t.val x ≠ 0 at hx
    rw [← he,Hom.mapSections_apply] at hx
    exact left_ne_zero_of_mul hx
  exact shortExact_replaceMiddle (shortExact_divisorAdditionSequence _ _ _ hf) _

end LineCocycle

end ComplexGeometry
