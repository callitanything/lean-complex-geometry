module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic

/-!
# Excision on an arbitrary subset of a chart domain

Compare the map of pairs induced by the chart on a subset with the
local homology isomorphism for the full chart.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti

universe u v w

namespace ComplexGeometry.Singular

variable {X E : Type w} [TopologicalSpace X]
  [TopologicalSpace E] (e : OpenPartialHomeomorph X E)
  {x : X} (hx : x ∈ e.source) {D : Set X} (hs : D ⊆ e.source)

/-- The map of pairs induced by a chart on a smaller subset. -/
def chartPairMap :
    TopPair.interPair (X := TopCat.of X) D {x}ᶜ ⟶
      TopPair.ofSubset (X := TopCat.of E) {e x}ᶜ :=
  TopPair.interPairMap (X := TopCat.of X) (Y := TopCat.of X) (𝟙 (TopCat.of X)) (A := D) (A' := e.source)
      (B := {x}ᶜ) (B' := {x}ᶜ) (show Set.MapsTo (𝟙 (TopCat.of X)) D e.source from hs)
      (show Set.MapsTo (𝟙 (TopCat.of X)) {x}ᶜ {x}ᶜ from Set.mapsTo_id _) ≫
    (TopPair.ofSubsetIso (X := TopCat.of e.source) (Y := TopCat.of e.target)
      e.toHomeomorphSourceTarget (B := Subtype.val ⁻¹' {x}ᶜ) (B' := Subtype.val ⁻¹' {e x}ᶜ)
      fun z ↦ (e.injOn.eq_iff z.property hx).not.symm).hom ≫
    TopPair.excisionMap (X := TopCat.of E) e.target {e x}ᶜ

theorem chartPairMap_snd_apply (z : (Subtype.val ⁻¹' ({x}ᶜ : Set X) : Set D)) :
    (TopPair.Hom.snd (chartPairMap e hx hs) z).val = e z.val.val := by
  have hcomp {P Q T : TopPair.{w}} (f : P ⟶ Q) (g : Q ⟶ T) :
      TopPair.Hom.snd (f ≫ g) = TopPair.Hom.snd f ≫ TopPair.Hom.snd g := rfl
  erw [chartPairMap, hcomp, hcomp,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    TopPair.excisionMap_snd_apply, TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_snd_apply,
    TopCat.ofHom_apply,
    OpenPartialHomeomorph.toHomeomorphSourceTarget_apply_coe,
    TopPair.interPairMap_snd_apply]
  rfl

variable [T1Space X] [T1Space E] {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]

@[reassoc]
theorem chartPairMap_homology (R : C) (k : ℕ) :
    TopPair.singularHomologyMap (chartPairMap e hx hs) R k =
      TopPair.singularHomologyMap (TopPair.excisionMap (X := TopCat.of X) D {x}ᶜ) R k ≫
        (singularHomologyComplSingletonIsoOfChart R e hx k).hom := by
  rw [chartPairMap, TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp,
    ← singularHomologyMap_excisionMap_comp_singularHomologyComplSingletonIsoOfChart_hom R e hx k,
    ← Category.assoc, ← TopPair.singularHomologyMap_comp, TopPair.interPairMap_comp_excisionMap,
    TopPair.ofSubsetMap_id, Category.comp_id]

end ComplexGeometry.Singular
