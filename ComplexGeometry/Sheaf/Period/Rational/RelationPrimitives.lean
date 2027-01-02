module

import ComplexGeometry.Sheaf.Period.Primitive.FixedCocycle
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass
import ComplexGeometry.Sheaf.Cohomology.DegreeOne.FirstCechRepresentative

/-!
# Simultaneous primitives of a family of coefficient maps
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module
open ANNS.ChapterII

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {J : Type} {P : Type} [AddCommGroup P]

/-- The same primitives test every additive combination of coordinates
which happens to be holomorphic on the chosen open sets. -/
theorem exists_primitives_of_constantHolomorphicClass_eq_zero
    (u : Hs (GX (TopCat.of X) P) 1) (k : J → P →+ ℂ)
    (h : ∀ j, constantHolomorphicClass E X (k j) 1 u = 0) :
    ∃ (U : X → Opens X) (g : X → X → J → ℂ), (∀ i, i ∈ U i) ∧
      (∀ i j x, x ∈ U i → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ g i y j) x) ∧
      (∀ i l x, x ∈ U i → x ∈ U l → ∀ᶠ y in 𝓝 x, g l y - g i y = g l x - g i x) ∧
      ∀ f : (J → ℂ) →+ ℂ, (∀ i x, x ∈ U i →
        ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ f (g i y)) x) →
        constantHolomorphicClass E X (f.comp (AddMonoidHom.pi k)) 1 u = 0 := by
  obtain ⟨U,hU,hu,z,hz,he⟩ := exists_centered_cech_one (GX (TopCat.of X) P) u
  subst u
  choose a ha hd using fun j ↦
    (constantHolomorphicClass_eq_zero_iff_primitive _ hu z hz).mp (h j)
  let g : X → X → J → ℂ := fun i x j ↦ a j i x
  have hdiff (i l x) (hi : x ∈ U i) (hl : x ∈ U l) :
      AddMonoidHom.pi k (Transition.value z i l x) = g l x - g i x :=
    funext fun j ↦ hd j i l x hi hl
  refine ⟨U,g,hU,fun i j ↦ ha j i,?_,?_⟩
  · intro i l x hi hl
    let V := (U i : Set X) ∩ U l
    have hv : IsOpen V := (U i).isOpen.inter (U l).isOpen
    let y : V := ⟨x,hi,hl⟩
    have e : map (Subtype.val : V → X) (𝓝 y) = 𝓝 x :=
      (map_nhds_subtypeVal y).trans (nhdsWithin_eq_nhds.mpr (hv.mem_nhds y.property))
    rw [← e, eventually_map]
    filter_upwards [(Transition.value_local z i l).eventually_eq y] with w hw
    rw [← hdiff i l x hi hl, ← hdiff i l w w.property.1 w.property.2]
    exact congrArg (AddMonoidHom.pi k) hw
  · intro f hf
    apply (constantHolomorphicClass_eq_zero_iff_primitive _ hu z hz).mpr
    refine ⟨_,hf,fun i l x hi hl ↦ ?_⟩
    rw [AddMonoidHom.comp_apply, hdiff i l x hi hl, map_sub]

end ComplexGeometry
