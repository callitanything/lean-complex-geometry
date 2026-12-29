module

public import ComplexGeometry.Sheaf.Module.RationalExtension.Arrows
public import Oka.LocalImage
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The inclusion of the first line and local lifts of the quotient
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RationalExtension

open CategoryTheory Opposite

variable {E : Type*} {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (T : RationalExtension X ι) {U V W : Opens X}

variable (E)

theorem inclusion_projection : T.inclusion E ≫ T.projection E = 0 := by
  ext V
  rfl

def shortComplex : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E X)) :=
  ShortComplex.mk _ _ (T.inclusion_projection E)

theorem mono_inclusion : Mono (T.inclusion E) := by
  apply (SheafOfModules.forget (holomorphicStructureSheaf E X)).mono_of_mono_map
  apply PresheafOfModules.mono_of_injective
  intro W a b h
  exact ContMDiffMap.ext fun p ↦ congrArg (fun s : T.sections E (unop W) ↦ (s.val p).1) h

theorem epi_projection : Epi (T.projection E) := by
  apply Oka.Transfer.epi_of_lifts
  intro U t p hp
  let W := U ⊓ T.domain (T.indexAt p)
  let b : HolomorphicFunction E W :=
    Oka.Transfer.rst (SheafOfModules.unit (holomorphicStructureSheaf E X))
      (inf_le_left : W ≤ U) t
  exact ⟨W,inf_le_left,⟨hp,T.mem_domain p⟩,
    T.inFrame (i := T.indexAt p) inf_le_right 0 b,rfl⟩

end ComplexGeometry.RationalExtension
