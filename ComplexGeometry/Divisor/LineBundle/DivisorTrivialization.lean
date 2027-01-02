module

import ComplexGeometry.Curve.Divisor.Section.DivisorUnit
public import ComplexGeometry.Divisor.LineBundle.DivisorSectionMap
import ComplexGeometry.Sheaf.Stalk.StalkExact
import ComplexGeometry.Sheaf.Stalk.StalkIsomorphism
import ComplexGeometry.Sheaf.Stalk.StalkScalarAction

/-!
# Triviality and single generators on a divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer holomorphicGerms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {U V : Opens M} {x : M}
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

theorem moduleStalkMap_id (v : moduleStalk A x) : moduleStalkMap x (𝟙 A) v = v := by
  obtain ⟨U,_,hx,a,rfl⟩ := exists_moduleGerm v (show x ∈ (⊤ : Opens M) from trivial)
  rw [moduleStalkMap_germ]
  rfl

theorem bijective_moduleStalkMap (x : M) (φ : A ⟶ B) [IsIso φ] :
    Bijective (moduleStalkMap x φ) := by
  refine bijective_iff_has_inverse.mpr ⟨moduleStalkMap x (inv φ),?_,?_⟩
  · intro v
    rw [← moduleStalkMap_comp,IsIso.hom_inv_id,moduleStalkMap_id]
  · intro w
    rw [← moduleStalkMap_comp,IsIso.inv_hom_id,moduleStalkMap_id]

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

namespace LineCocycle

variable {ι : Type*} {L : LineCocycle E M ι} {s : L.sections}

theorem IsDivisorGenerator.map {e : moduleStalk A x} (h : IsDivisorGenerator s e)
    (φ : A ⟶ B) [IsIso φ] : IsDivisorGenerator s (moduleStalkMap x φ e) := by
  have hb := bijective_moduleStalkMap x φ
  constructor
  · intro w
    obtain ⟨v,rfl⟩ := hb.2 w
    obtain ⟨g,rfl⟩ := h.generates v
    exact ⟨g,moduleStalkMap_smul _ _ _⟩
  · intro g
    rw [← moduleStalkMap_smul,← map_zero (moduleStalkMap x φ),hb.1.eq_iff,h.annihilator]

namespace IsDivisorLine

variable (h : IsDivisorLine s A)

theorem isIso_sectionMap_iff (u : moduleCohomology A 0) :
    IsIso (h.sectionMap u) ↔ ∀ x, IsDivisorGenerator s (cohomologyZeroGerm A x u) := by
  refine ⟨fun _ x ↦ ?_,h.isIso_sectionMap u⟩
  have he := (isDivisorGenerator_unit s x).map (h.sectionMap u)
  rwa [← cohomologyZeroGerm_naturality,h.sectionMap_one] at he

include h in
theorem trivial_iff :
    Nonempty (divisorStructureModule s ≅ A) ↔
      ∃ u : moduleCohomology A 0, ∀ x, IsDivisorGenerator s (cohomologyZeroGerm A x u) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨_,(h.isIso_sectionMap_iff (moduleCohomologyMap 0 e.hom (divisorOne s))).mp ?_⟩
    rw [h.sectionMap_of_one]
    infer_instance
  rintro ⟨u,hu⟩
  exact ⟨h.trivialization u hu⟩

end IsDivisorLine

end LineCocycle

end ComplexGeometry
