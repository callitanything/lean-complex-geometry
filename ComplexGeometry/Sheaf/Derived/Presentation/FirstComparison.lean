module

public import ComplexGeometry.Sheaf.Derived.Presentation.FirstPresentation

/-!
# Comparison from a short exact sequence to an injective resolution
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ComplexGeometry

namespace DirectImage

variable {C : Type*} [Category C] [Abelian C]
  {T : ShortComplex C} (hT : T.ShortExact)
  {F : C} (J : InjectiveResolution F) (a : T.X₁ ⟶ F)

include hT in
theorem exists_firstComparison :
    ∃ u : T ⟶ firstSyzygyRow J, u.τ₁ = a := by
  let : Mono T.f := hT.mono_f
  let : Epi T.g := hT.epi_g
  let v : T.X₂ ⟶ J.cocomplex.X 0 := Injective.factorThru (a ≫ J.ι.f 0) T.f
  have hv : T.f ≫ v = a ≫ J.ι.f 0 := Injective.comp_factorThru _ _
  have hz : T.f ≫ (v ≫ toFirstCycles J) = 0 := by
    rw [← Category.assoc, hv, Category.assoc, firstSyzygyRow_zero, comp_zero]
  refine ⟨{ τ₁ := a, τ₂ := v, τ₃ := hT.exact.desc (v ≫ toFirstCycles J) hz
            comm₁₂ := ?_, comm₂₃ := ?_ }, rfl⟩
  · exact hv.symm
  · exact (hT.exact.g_desc _ _).symm

def firstComparison : T ⟶ firstSyzygyRow J :=
  (exists_firstComparison hT J a).choose

theorem firstComparison_τ₁ : (firstComparison hT J a).τ₁ = a := by
  exact (exists_firstComparison hT J a).choose_spec

end DirectImage

end ComplexGeometry
