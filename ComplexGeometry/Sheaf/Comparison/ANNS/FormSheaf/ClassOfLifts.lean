module

public import ComplexGeometry.Sheaf.Cohomology.Connecting.LocalLifts
public import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.Coefficients

/-!
# Classes of closed forms of degree one from local primitives

Let `τ` be a closed form of type `(p,1)` with primitives `c₀` and `c₁` for `∂̄` on two
open sets that cover the space. The difference of the primitives is a holomorphic
form. If it corresponds to the difference of lifts of a section of another sheaf,
then the connecting class of the section is the negative of the class of `τ`. The
sign is that of `encodedEquiv_classOf` in degree one.
-/

@[expose] public noncomputable section

open TopologicalSpace CategoryTheory CategoryTheory.Limits Opposite IsManifold
open scoped ContDiff Manifold Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII
open HolBundle HolBundle.Presentation

namespace ComplexGeometry.ANNSComparison.FormSheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) {r s p : ℕ}
  {B : HolBundle.Object (coordinateAtlas E M e) r} {F : HolBundle.Object (coordinateAtlas E M e) s}
  {W : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

set_option maxHeartbeats 400000 in
/-- The connecting class of `t` is the negative of the class of `τ`. -/
theorem encodedEquiv_of_lifts (C : B.data.Encoding F.data p) (i : changeBase E M e W ≅ F.sheaf)
    {T : ShortComplex (Sheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0})}
    (hT : T.ShortExact) (j : T.X₁ ⟶ additiveSheaf W) {U₀ U₁ : Opens M} (hU : U₀ ⊔ U₁ = ⊤)
    (t : T.X₃.obj.obj (op ⊤)) (b₀ : T.X₂.obj.obj (op U₀)) (b₁ : T.X₂.obj.obj (op U₁))
    (h₀ : T.g.hom.app (op U₀) b₀ = OrderedCech.res T.X₃.obj le_top t)
    (h₁ : T.g.hom.app (op U₁) b₁ = OrderedCech.res T.X₃.obj le_top t)
    (a : T.X₁.obj.obj (op (U₀ ⊓ U₁)))
    (ha : T.f.hom.app (op (U₀ ⊓ U₁)) a =
      OrderedCech.res T.X₂.obj inf_le_right b₁ - OrderedCech.res T.X₂.obj inf_le_left b₀)
    (τ : ANNS.NonnegativeCohomology.cycles (B.data.dbar ⊤ p) 1)
    (c₀ : B.data.Form U₀ p 0) (c₁ : B.data.Form U₁ p 0)
    (hc₀ : B.data.dbar U₀ p 0 c₀ = B.data.restrictForm p 1 le_top τ.val)
    (hc₁ : B.data.dbar U₁ p 0 c₁ = B.data.restrictForm p 1 le_top τ.val)
    (hc : (show closedSubmodule B.data p 0 (U₀ ⊓ U₁) from
      (coefficientIso E M e C i).hom.val.app (op (U₀ ⊓ U₁)) (j.hom.app (op (U₀ ⊓ U₁)) a)).val =
        B.data.restrictForm p 0 inf_le_right c₁ - B.data.restrictForm p 0 inf_le_left c₀) :
    Sheaf.H.map j 1 (Sheaf.H.δ hT 0 1 rfl
      ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens (TopCat.of M)))).symm t)) =
      -encodedEquiv E M e B W C i 1
        (ANNS.NonnegativeCohomology.classOf _ (fun _ v ↦ B.data.dbar_square v) 1 τ) := by
  let Φ := additiveSheafMap (coefficientIso E M e C i).hom
  let hS := Oka.Grauert.under_exact (shortExact E M e B.data p 0)
  let τ' : closedSubmodule B.data p 1 ⊤ := ⟨τ.val,τ.property⟩
  have h := δ_eq_of_two_lifts (X := TopCat.of M) hT hS (j ≫ Φ) hU t τ' b₀ b₁ c₀ c₁ h₀ h₁
    (Subtype.ext hc₀) (Subtype.ext hc₁) a ha hc
  have hk := encodedEquiv_classOf E M e C i 1 τ
  have hs : ResolutionSign.sign 1 = -1 := by decide
  rw [hs,neg_one_zsmul] at hk
  apply (moduleCohomologyEquiv 1 (coefficientIso E M e C i)).injective
  refine Eq.trans ?_ (map_neg (moduleCohomologyMap 1 (coefficientIso E M e C i).hom) _).symm
  refine Eq.trans ?_ (congrArg Neg.neg hk).symm
  rw [neg_neg]
  exact (Sheaf.H.map_comp_apply j Φ _).symm.trans h

end ComplexGeometry.ANNSComparison.FormSheaf
