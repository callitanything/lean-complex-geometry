module

public import ComplexGeometry.Fibration.Residue.Trace.ResidueTraceHom
public import ComplexGeometry.Divisor.DefiningSection.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The residue on the quotient by lifted principal parts
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

namespace LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {L : LineCocycle E M ι} {s : L.sections}
  {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] [T2Space D]
  {j : D → M} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hs : IsDefiningSection s (range j))
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (he : Topology.IsClosedEmbedding j)
  (hd : ∀ y, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (hf : ∀ b, ((p ∘ j) ⁻¹' {b}).Finite)
  (η : (canonicalLine E M).sections)

namespace IsDefiningSection

/-- The trace on the principal parts of the given divisor. -/
def principalPartsTrace :
    (holomorphicPushforward hp).obj
      ((holomorphicPushforward hj).obj (L.pullback hj).moduleSheaf) ⟶
        (canonicalLine ℂ B).moduleSheaf :=
  residueTraceHom e hp s hj (fun y ↦ (hs.zero_iff (j y)).mpr (mem_range_self y)) hd
    (fun y ↦ hs.transverse (j y) ((hs.zero_iff (j y)).mpr (mem_range_self y)))
    (hpr.isClosedMap.comp he.isClosedMap) hf η

theorem principalPartsTrace_app (U : Opens B)
    (v : (L.pullback hj).sectionsOn (fiberTube (hp.comp hj).continuous U)) :
    (show (canonicalLine ℂ B).sectionsOn U from
      (principalPartsTrace hj hs e he hd hp hpr hf η).val.app (op U) v) =
    residueTraceOn e hp s hj (fun y ↦ (hs.zero_iff (j y)).mpr (mem_range_self y)) hd
    (fun y ↦ hs.transverse (j y) ((hs.zero_iff (j y)).mpr (mem_range_self y)))
    (hpr.isClosedMap.comp he.isClosedMap) hf U
      ((canonicalLine E M).toOpen (fiberTube hp.continuous U) η) v := rfl

variable [T2Space M]

theorem pullbackUnit_comp_principalPartsTrace :
    (holomorphicPushforward hp).map (L.pullbackUnit hj) ≫
      principalPartsTrace hj hs e he hd hp hpr hf η = 0 :=
  pullbackUnit_comp_residueTraceHom e hp s hj (fun y ↦ (hs.zero_iff (j y)).mpr (mem_range_self y)) hd
    (fun y ↦ hs.transverse (j y) ((hs.zero_iff (j y)).mpr (mem_range_self y)))
    (hpr.isClosedMap.comp he.isClosedMap) hf η hpr he.injective
    (fun x ↦ (hs.zero_iff x).mp)

/-- The homomorphism on principal parts modulo all local lifts.
This construction does not require vanishing of a higher direct image. -/
def quotientTrace :
    cokernel ((holomorphicPushforward hp).map (L.pullbackUnit hj)) ⟶
      (canonicalLine ℂ B).moduleSheaf :=
  cokernel.desc _ _ (pullbackUnit_comp_principalPartsTrace hj hs e he hd hp hpr hf η)

theorem quotientTrace_π :
    cokernel.π ((holomorphicPushforward hp).map (L.pullbackUnit hj)) ≫
      quotientTrace hj hs e he hd hp hpr hf η = principalPartsTrace hj hs e he hd hp hpr hf η :=
  cokernel.π_desc _ _ _

end IsDefiningSection

end LineCocycle

end ComplexGeometry
