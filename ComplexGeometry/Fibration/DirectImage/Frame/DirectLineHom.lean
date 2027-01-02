module

public import ComplexGeometry.Fibration.DirectImage.Adjunction
public import ComplexGeometry.LineBundle.Sheaf.FullFaithful

/-!
# Linear adjunction for the direct image of a line
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory

namespace LineCocycle

variable {E F ι κ ν : Type*} {X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace F B] {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  (L : LineCocycle F B ι) {A : LineCocycle F B ν} {K : LineCocycle E X κ}
  (α : A.moduleSheaf ≅ (holomorphicPushforward hp).obj K.moduleSheaf)

/-- Adjunction for a direct image represented by a holomorphic line.
The forward map is composition with evaluation after pullback. -/
def directLineHomEquiv : L.Hom A ≃ₗ[ℂ] (L.pullback hp).Hom K := by
  let f : L.Hom A →ₗ[ℂ] (L.pullback hp).Hom K :=
    { toFun := fun a ↦ (evaluationHom hp α.hom).comp (a.pullback hp)
      map_add' := by
        intro a b
        apply Subtype.ext
        funext x
        exact mul_add _ (a.val (p x)) (b.val (p x))
      map_smul' := by
        intro z a
        apply Subtype.ext
        funext x
        exact mul_left_comm ((evaluationHom hp α.hom).val x) z (a.val (p x)) }
  let e := (homEquivModuleMap L A).trans
    (((CategoryTheory.Iso.refl L.moduleSheaf).homCongr α).trans (directMapEquiv hp L K).symm)
  have he : ⇑f = ⇑e := by
    funext a
    change (evaluationHom hp α.hom).comp (a.pullback hp) =
      evaluationHom hp ((𝟙 _) ≫ a.moduleMap ≫ α.hom)
    rw [Category.id_comp, evaluationHom_comp_moduleMap]
  exact LinearEquiv.ofBijective f (by rw [he]; exact e.bijective)

theorem directLineHomEquiv_apply (a : L.Hom A) :
    L.directLineHomEquiv hp α a = (evaluationHom hp α.hom).comp (a.pullback hp) := rfl

@[simp] theorem directLineHomEquiv_identity :
    A.directLineHomEquiv hp α (Hom.identity A) = evaluationHom hp α.hom := by
  rw [directLineHomEquiv_apply]
  apply Subtype.ext
  funext x
  exact mul_one _

theorem evaluationHom_ne_zero_of_iso [Nonempty B] : evaluationHom hp α.hom ≠ 0 := by
  rw [← directLineHomEquiv_identity, ne_eq, EmbeddingLike.map_eq_zero_iff]
  obtain ⟨y⟩ := ‹Nonempty B›
  intro hz
  exact one_ne_zero (α := ℂ) (congrFun (congrArg Subtype.val hz) y)

end LineCocycle

end ComplexGeometry
