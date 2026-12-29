module

public import ComplexGeometry.LineBundle.Stalk.LineStalkPower
public import ComplexGeometry.Divisor.LineBundle.DivisorTrivialization
public import ComplexGeometry.Sheaf.Stalk.StalkSectionGlue
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Taking powers modulo a divisor equation in the preferred local frame
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory Opposite Oka.Transfer holomorphicGerms

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {x : X} {U : Opens X}
  {ι κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ} {s : L.sections}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

/-- Congruence modulo the entire equation passes to powers. -/
theorem divisorGerm_pow_eq_of_eq {a b : holomorphicGerms E x}
    (h : divisorGerm s K x a = divisorGerm s K x b) (n : ℕ) :
    divisorGerm s (K.power n) x (a ^ n) = divisorGerm s (K.power n) x (b ^ n) := by
  rw [← sub_eq_zero,← map_sub,divisorGerm_eq_zero_iff] at h ⊢
  exact dvd_trans h (sub_dvd_pow_sub_pow _ _ n)

theorem divisorGerm_stalkEquiv_moduleGerm (s : L.sections) (hx : x ∈ U) (a : K.sectionsOn U) :
    divisorGerm s K x (K.stalkEquiv x (moduleGerm K.moduleSheaf hx a)) =
      moduleGerm (divisorModule s K) hx ((divisorProjection s K).val.app (op U) a) := by
  erw [← moduleStalkMap_germ (divisorProjection s K) hx a]
  change moduleStalkMap _ _ ((K.stalkEquiv x).symm (K.stalkEquiv x _)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The section on the quotient has a single ambient representative on
a neighbourhood. This makes no reducedness assumption on the section. -/
theorem exists_local_lift_divisorModule (u : moduleCohomology (divisorModule s K) 0)
    (x : X) :
    ∃ (V : Opens X) (_ : x ∈ V) (a : K.sectionsOn V), ∀ y (hy : y ∈ V),
      divisorGerm s K y (K.stalkEquiv y (moduleGerm K.moduleSheaf hy a)) =
        cohomologyZeroGerm _ y u := by
  obtain ⟨b,hb⟩ := surjective_moduleStalkMap x (divisorProjection s K) (cohomologyZeroGerm _ x u)
  obtain ⟨W,_,hx,a,rfl⟩ := exists_moduleGerm b (show x ∈ (⊤ : Opens X) from mem_univ x)
  rw [moduleStalkMap_germ] at hb
  change K.sectionsOn W at a
  obtain ⟨V,hv,i,_,he⟩ := moduleGerm_eq (show moduleGerm (divisorModule s K) hx
    ((divisorProjection s K).val.app (op W) a) =
      moduleGerm (divisorModule s K) (show x ∈ (⊤ : Opens X) from mem_univ x)
        (moduleCohomologyZero _ u) from hb)
  refine ⟨V,hv,K.restrictSections i a,fun y hy ↦ ?_⟩
  have h : moduleGerm K.moduleSheaf hy (K.restrictSections i a) =
      moduleGerm K.moduleSheaf (i hy) a := moduleGerm_res (A := K.moduleSheaf) i hy a
  rw [h,divisorGerm_stalkEquiv_moduleGerm,← moduleGerm_res i hy,he,moduleGerm_res]
  rfl

end ComplexGeometry.LineCocycle
