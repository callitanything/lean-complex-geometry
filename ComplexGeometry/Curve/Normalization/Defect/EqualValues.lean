module

public import ComplexGeometry.Curve.Normalization.Defect.BranchValues
import ComplexGeometry.Manifold.Immersion.SurjectiveGerms

/-!
# Equality in the lower bound from independent branch values
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M} {b : B} {x : M}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)

open Module

namespace holomorphicGerms

variable (a : ↥(i ⁻¹' {x}))

/-- Every family of germs with the same value extends from a single germ. -/
def ExtendsEqualValues (x : M) : Prop :=
  ∀ u : (∀ c : ↥(i ⁻¹' {x}), ↥(holomorphicGerms F c.val)),
    (∀ c d, value (u c) = value (u d)) → ∃ v, fiberPullback hi x v = u

theorem injective_branchValues_iff :
    Injective (branchValues hi a) ↔ ExtendsEqualValues hi x := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  constructor
  · intro h u hu
    have he : branchValues hi a (Submodule.Quotient.mk u, 0) = 0 := by
      funext c
      rw [branchValues_mk,hu c a,sub_self,add_zero]
      rfl
    exact (Submodule.Quotient.mk_eq_zero (LinearMap.range (fiberPullback hi x).toLinearMap)).mp
      (congrArg Prod.fst (h _ he))
  · rintro h ⟨w,z⟩ he
    obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective _ w
    have hv (c : ↥(i ⁻¹' {x})) : value (u c) - value (u a) + z = 0 := congrFun he c
    have hz : z = 0 := by simpa using hv a
    subst z
    have hx (c : ↥(i ⁻¹' {x})) : value (u c) = value (u a) :=
      sub_eq_zero.mp (by simpa using hv c)
    exact Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr
      (h u (fun c d ↦ (hx c).trans (hx d).symm))) rfl

theorem card_eq_finrank_fiberQuotient_add_one_iff (hf : (i ⁻¹' {x}).Finite)
    (hn : (i ⁻¹' {x}).Nonempty) [FiniteDimensional ℂ (fiberQuotient hi x)] :
    Nat.card ↥(i ⁻¹' {x}) = finrank ℂ (fiberQuotient hi x) + 1 ↔ ExtendsEqualValues hi x := by
  let := hf.fintype
  let b : ↥(i ⁻¹' {x}) := Classical.choice hn.to_subtype
  rw [← injective_branchValues_iff hi b,Nat.card_eq_fintype_card,
    ← finrank_pi ℂ,← finrank_self ℂ,← finrank_prod]
  constructor
  · exact fun he ↦ (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he.symm).mpr
      (surjective_branchValues hi b)
  · intro h
    exact (LinearEquiv.ofBijective _ ⟨h,surjective_branchValues hi b⟩).finrank_eq.symm

theorem ExtendsEqualValues.surjective_pullback (h : ExtendsEqualValues hi (i b)) :
    Surjective (pullback (hi b)) := by
  classical
  intro v
  let d : ↥(i ⁻¹' {i b}) := ⟨b,rfl⟩
  let g := v - algebraMap ℂ (holomorphicGerms F b) (value v)
  let u : ∀ c : ↥(i ⁻¹' {i b}), ↥(holomorphicGerms F c.val) :=
    Pi.single d (show holomorphicGerms F d.val from g)
  have hv (c : ↥(i ⁻¹' {i b})) : value (u c) = 0 := by
    by_cases he : c = d
    · subst c
      have hg : value g = 0 := by simp [g]
      rw [show u d = g from Pi.single_eq_same _ _]
      exact hg
    · rw [show u c = 0 from Pi.single_eq_of_ne he _,map_zero]
  obtain ⟨w,hw⟩ := h u (fun c e ↦ (hv c).trans (hv e).symm)
  have he : pullback (hi b) w = g := (congrFun hw d).trans (Pi.single_eq_same _ _)
  refine ⟨w + algebraMap ℂ (holomorphicGerms E (i b)) (value v), ?_⟩
  rw [map_add,he,AlgHom.commutes,sub_add_cancel]

theorem ExtendsEqualValues.injective_mfderiv [IsManifold 𝓘(ℂ,F) ∞ B]
    (h : ExtendsEqualValues hi (i b)) : Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i b) :=
  injective_mfderiv_of_surjective_pullback hi (h.surjective_pullback hi)


end holomorphicGerms

end ComplexGeometry
