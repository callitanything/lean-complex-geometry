module

public import ComplexGeometry.Sheaf.Derived.Presentation.DerivedFirstCycles

/-!
# The first right derived functor as a quotient of direct images
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ComplexGeometry

namespace DirectImage

variable {C : Type*} [Category C] [Abelian C] {F : C}
  (J : InjectiveResolution F)
  {D : Type*} [Category D] [Abelian D]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
  [HasInjectiveResolutions C]

/-- The first right derived functor computed using the specified resolution. -/
def firstIso :
    (G.rightDerived 1).obj F ≅ (firstComplex J G).homology :=
  J.isoRightDerivedObj G 1 ≪≫
    (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex).homologyIsoSc'
      0 1 2 (by simp) (by simp))

def firstProjection : G.obj (firstCycles J) ⟶ (G.rightDerived 1).obj F :=
  firstCyclesMap J G ≫ (firstComplex J G).homologyπ ≫ (firstIso J G).inv

omit [PreservesFiniteLimits G] in
theorem firstProjection_zero :
    G.map (toFirstCycles J) ≫ firstProjection J G = 0 := by
  dsimp only [firstProjection]
  rw [← Category.assoc, toFirstCycles_map, ← Category.assoc,
    ShortComplex.toCycles_comp_homologyπ, zero_comp]

theorem firstProjection_epi : Epi (firstProjection J G) := by
  let : IsIso (firstCyclesMap J G) := isIso_firstCyclesMap J G
  dsimp only [firstProjection]
  infer_instance

theorem firstProjection_exact :
    (ShortComplex.mk _ _ (firstProjection_zero J G)).Exact := by
  let : IsIso (firstCyclesMap J G) := isIso_firstCyclesMap J G
  let S := firstComplex J G
  let T : ShortComplex D := ShortComplex.mk S.toCycles S.homologyπ S.toCycles_comp_homologyπ
  have ht : T.Exact := ShortComplex.exact_of_g_is_cokernel T S.homologyIsCokernel
  let φ : (ShortComplex.mk _ _ (firstProjection_zero J G)) ⟶ T := {
    τ₁ := 𝟙 _
    τ₂ := firstCyclesMap J G
    τ₃ := (firstIso J G).hom
    comm₁₂ := by simp [T, S, toFirstCycles_map]
    comm₂₃ := by simp [T, S, firstProjection, Category.assoc] }
  let : Epi φ.τ₁ := by change Epi (𝟙 _); infer_instance
  let : IsIso φ.τ₂ := by change IsIso (firstCyclesMap J G); infer_instance
  let : Mono φ.τ₃ := by change Mono (firstIso J G).hom; infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr ht

end DirectImage

end ComplexGeometry
