module

public import ComplexGeometry.Surface.Inoue.Basic
public import ComplexGeometry.Surface.Inoue.Upper.Family.FamilyOpen
import ComplexGeometry.Surface.Inoue.Upper.Height

/-!
# Product and varying local models for families of Inoue surfaces
-/

@[expose] public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff ComplexGeometry.InouePlus

namespace ComplexGeometry

/-- A product with an Inoue surface or the pullback of the positive
family by a holomorphic parameter. The equivalence has to be over the
entire base. In local applications the base here is an open set. -/
inductive HasInoueModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] {B : Type*}
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
    [LocallyCompactSpace B] (π : X → B) : Prop where
  | product {F : Type} [TopologicalSpace F] [ChartedSpace (ℂ × ℂ) F]
      (h : IsInoueSurface (ℂ × ℂ) F)
      (e : (F × B) ≃ₘ^∞⟮𝓘(ℂ,ℂ × ℂ).prod 𝓘(ℂ), 𝓘(ℂ,E)⟯ X)
      (he : ∀ x, π (e x) = x.2)
  | pullback (P : InouePlus) {g : B → ℂ} (hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g)
      (e : P.Pullback hg ≃ₘ^∞⟮𝓘(ℂ,(ℂ × ℂ) × ℂ), 𝓘(ℂ,E)⟯ X)
      (he : ∀ x, π (e x) = P.toBase hg x)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] {B : Type*}
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [LocallyCompactSpace B]

theorem HasInoueModel.exists_upperFamilyCover {π : X → B} (h : HasInoueModel E π) :
    ∃ p : InouePlane × B → X, IsUpperFamilyCover 𝓘(ℂ,E) π p := by
  cases h with
  | product h e he =>
    obtain ⟨H,q,hH,hq,hd⟩ := h.hasExpandingCover
    exact ⟨_, (IsUpperFamilyCover.product 𝓘(ℂ,ℂ × ℂ) B hH hq hd).transport e (funext he)⟩
  | pullback P hg e he =>
    exact ⟨_, (P.pullbackCover hg).transport e (funext he)⟩

local instance (U : Opens B) : LocallyCompactSpace U :=
  U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace

/-- A model on the full inverse image of a neighborhood of one parameter. -/
def HasInoueModelAt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] (π : C(Y,B)) (b : B) : Prop :=
  ∃ U : Opens B, b ∈ U ∧ HasInoueModel E (UpperPatch.projection π U)

/-- Every parameter has a neighborhood on which the whole family
admits one of the two models. The choices can vary on overlaps. -/
def HasLocalInoueModels (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] (π : C(Y,B)) : Prop :=
  ∀ b, HasInoueModelAt E π b

theorem HasLocalInoueModels.isLocallyUpperFamily {π : C(X,B)} (h : HasLocalInoueModels E π) :
    IsLocallyUpperFamily 𝓘(ℂ,E) π := by
  apply isLocallyUpperFamily_iff.mpr
  intro b
  obtain ⟨U,hb,hU⟩ := h b
  exact ⟨U,hb,hU.exists_upperFamilyCover⟩

end ComplexGeometry
