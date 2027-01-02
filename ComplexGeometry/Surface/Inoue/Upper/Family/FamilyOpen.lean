module

public import ComplexGeometry.Surface.Inoue.Upper.Family.FamilyCover
public import ComplexGeometry.Surface.Inoue.Upper.Family.Patch
public import ComplexGeometry.Manifold.Open.OpenInclusion
public import ComplexGeometry.Manifold.Product.ProductCharts
public import ComplexGeometry.Surface.Inoue.Upper.Family.PatchRestriction
public import ComplexGeometry.Surface.Inoue.Period.LocalUpperPeriod
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.TypeStar

/-!
# Local covering models and their restrictions in the total space
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {B X E I : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace I] [ChartedSpace I X] {C : ModelWithCorners ℂ E I} {π : C(X, B)}

open Filter InouePlane
open scoped Topology

namespace UpperPatch

def preimage (π : C(X, B)) (U : Opens B) : Opens X :=
  ⟨π ⁻¹' (U : Set B), U.isOpen.preimage π.continuous⟩

def projection (π : C(X, B)) (U : Opens B) (x : preimage π U) : U := ⟨π x, x.property⟩

/-- A presentation on the actual open preimage gives a patch. -/
def ofCover {U : Opens B} {p : InouePlane × U → preimage π U}
    (hp : IsUpperFamilyCover C (projection π U) p) : UpperPatch C π where
  base := U
  p := Subtype.val ∘ p
  onto x hx := by
    obtain ⟨z, hz⟩ := hp.onto ⟨x, hx⟩
    exact ⟨z, congrArg Subtype.val hz⟩
  covering x hx := ((hp.covering ⟨x, hx⟩).subtypeVal_comp (π ⁻¹' (U : Set B))
    (preimage π U).isOpen).to_isEvenlyCovered_preimage
  chart z := (hp.chart z).comp _ _ (isLocalDiffeomorph_openVal C (preimage π U) _)
  over z := congrArg Subtype.val (hp.over z)
  orbits b := by
    obtain ⟨H, ha, he⟩ := hp.orbits b
    exact ⟨H, ha, fun x y ↦ Subtype.val_injective.eq_iff.trans (he x y)⟩

end UpperPatch

theorem isLocallyUpperFamily_iff :
    IsLocallyUpperFamily C π ↔ ∀ b : B, ∃ U : Opens B, b ∈ U ∧
      ∃ p : InouePlane × U → UpperPatch.preimage π U,
        IsUpperFamilyCover C (UpperPatch.projection π U) p := by
  constructor
  · intro h b
    obtain ⟨P, hb⟩ := h b
    exact ⟨P.base, hb, P.cover, P.isUpperFamilyCover⟩
  intro h b
  obtain ⟨U, hb, _, hp⟩ := h b
  exact ⟨UpperPatch.ofCover hp, hb⟩

namespace IsUpperFamilyCover

variable {ρ : X → B} {p : InouePlane × B → X} (hp : IsUpperFamilyCover C ρ p)

include hp in
theorem continuous_base : Continuous ρ := by
  apply (hp.covering.isLocalHomeomorph.isOpenMap.isQuotientMap
    hp.covering.continuous hp.onto).continuous_iff.mpr
  rw [show ρ ∘ p = Prod.snd from funext hp.over]
  exact continuous_snd

def fullPatch : UpperPatch C (⟨ρ, hp.continuous_base⟩ : C(X, B)) where
  base := ⊤
  p z := p (z.1, z.2.val)
  onto x _ := by
    obtain ⟨⟨z, b⟩, rfl⟩ := hp.onto x
    exact ⟨(z, ⟨b, trivial⟩), rfl⟩
  covering x _ := (hp.covering.comp_homeomorph
    ((Homeomorph.refl InouePlane).prodCongr (Homeomorph.Set.univ B))) x
  chart z := (isLocalDiffeomorph_prod (Diffeomorph.refl 𝓘(ℂ, ℂ × ℂ) InouePlane ∞).isLocalDiffeomorph
    (isLocalDiffeomorph_openVal 𝓘(ℂ, ℂ) (⊤ : Opens B)) z).comp _ _ (hp.chart _)
  over z := hp.over (z.1, z.2.val)
  orbits b := hp.orbits b.val

theorem isLocallyUpperFamily :
    IsLocallyUpperFamily C (⟨ρ, hp.continuous_base⟩ : C(X, B)) :=
  fun _ ↦ ⟨hp.fullPatch, trivial⟩

end IsUpperFamilyCover

end ComplexGeometry
