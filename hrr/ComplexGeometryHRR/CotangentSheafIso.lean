module

public import ComplexGeometryHRR.CotangentSectionModule

@[expose] public section

/-! The pointwise comparison commutes with restriction and identifies
the actual holomorphic section sheaf. -/
noncomputable section
namespace IndexInterop
open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.HolomorphicDeRham
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation ANNS.ChapterIII.ComplexTangent
open TopologicalSpace IsManifold Filter CategoryTheory Opposite
open scoped ContDiff Manifold Topology
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Every original holomorphic covector arises from one actual dual-bundle section. -/
theorem cotangentSectionToCore_bijective (U : Opens X) :
    Function.Bijective (cotangentSectionToCore E X e U) := by
  let P := (Tangent.cotangent (pure E X e)).data
  constructor
  · intro s t h
    apply P.predicate.ext
    intro y
    apply (covectorModelEquiv E e).symm.injective
    exact congrArg (fun f : HolomorphicDeRham.sections E U ↦ f.val y) h
  · intro s
    let f : U → Module.Dual ℂ (H n) := fun y ↦ covectorModelEquiv E e (s.val y)
    have hf : P.IsSection U f := (cotangent_section_iff E X e U s.val).mpr s.property
    refine ⟨P.ofSection hf, ?_⟩
    apply Subtype.ext
    funext y
    change (covectorModelEquiv E e).symm (P.predicate.ev (P.ofSection hf) y) = s.val y
    rw [P.ev_ofSection]
    exact (covectorModelEquiv E e).symm_apply_apply _

/-- The original cotangent sheaf and the section sheaf of the actual
ANNS holomorphic cotangent bundle agree over the transferred atlas. -/
def cotangentSheafIso :
    changeBase E X e (HolomorphicDeRham.cotangent E X) ≅
      (Tangent.cotangent (pure E X e)).data.sheaf := by
  let a : (Tangent.cotangent (pure E X e)).data.sheaf ≅
      changeBase E X e (HolomorphicDeRham.cotangent E X) :=
    (SheafOfModules.forget _).preimageIso
      (PresheafOfModules.isoMk
        (fun U ↦ (LinearEquiv.ofBijective (cotangentSectionToCore E X e U.unop)
          (cotangentSectionToCore_bijective E X e U.unop)).toModuleIso)
        (by intro A B f; ext; rfl))
  exact a.symm

end IndexInterop
