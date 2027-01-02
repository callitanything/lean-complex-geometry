module

import ComplexGeometry.AnalyticSet.Extremum.HolomorphicMinimum
public import ANNS.ChapterII.AdditiveLocalFunctions
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Topology.Connectedness.LocalImaginaryMinimum

/-!
# Locally extendible functions on a subset of a complex manifold
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open ANNS.ChapterII

variable {E : Type*} {M : Type} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M] {Z : Set M} {U : Opens ↥Z}

variable (E) in
/-- The underlying set may be singular. An extension is required only
near the point under consideration. -/
def IsHolomorphicRestriction (g : U → ℂ) : Prop :=
  ∀ x : U, ∃ f : M → ℂ, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f x.val.val ∧
    ∀ᶠ y in 𝓝 x, g y = f y.val.val

theorem IsHolomorphicRestriction.continuous {g : U → ℂ}
    (h : IsHolomorphicRestriction E g) : Continuous g := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨f, hf, he⟩ := h x
  have hc : ContinuousAt (fun y : U ↦ f y.val.val) x :=
    ContinuousAt.comp (f := fun y : U ↦ y.val.val) hf.continuousAt (show ContinuousAt (fun y : U ↦ y.val.val) x from
      (continuous_subtypeVal.comp continuous_subtypeVal).continuousAt)
  exact hc.congr_of_eventuallyEq he

theorem IsAnalyticHypersurface.constantAtImaginaryMin [IsManifold 𝓘(ℂ, E) ∞ M]
    [FiniteDimensional ℂ E] (hz : IsAnalyticHypersurface E Z)
    {g : U → ℂ} (h : IsHolomorphicRestriction E g) : ConstantAtImaginaryMin g := by
  intro x hm
  obtain ⟨f, hf, he⟩ := h x
  have hfx : g x = f x.val.val := he.self_of_nhds
  have hZ : ∀ᶠ z : Z in 𝓝 x.val, ∀ hz : z ∈ U,
      (f x.val.val).im ≤ (f z.val).im := by
    rw [← U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x, eventually_map]
    filter_upwards [he, hm] with y hy hmin hyU
    change (g x).im ≤ (g y).im at hmin
    rw [hfx, hy] at hmin
    exact hmin
  have hM : ∀ᶠ y in 𝓝 x.val.val, y ∈ Z → (f x.val.val).im ≤ (f y).im := by
    apply eventually_nhdsWithin_iff.mp
    rw [← map_nhds_subtypeVal x.val, eventually_map]
    filter_upwards [hZ, U.isOpen.mem_nhds x.property] with z hz hzu
    exact hz hzu
  have hconst := hz.eventually_eq_of_im_min x.val.property hf hM
  have ht : Tendsto (fun y : U ↦ y.val.val) (𝓝 x) (𝓝 x.val.val) :=
    (continuous_subtypeVal.comp continuous_subtypeVal).continuousAt.tendsto
  filter_upwards [ht.eventually hconst, he] with y hy hye
  rw [hye, hfx]
  exact hy y.val.property

variable (E) in
/-- The additive sheaf of holomorphic functions on the reduced subset. -/
def holomorphicRestrictions (Z : Set M) : AddLocal (TopCat.of Z) ℂ where
  pred := fun f ↦ IsHolomorphicRestriction E f
  res := by
    intro V W i g hg x
    obtain ⟨f, hf, he⟩ := hg (⟨x.val, i.le x.property⟩ : W)
    refine ⟨f, hf, ?_⟩
    exact ((Opens.isOpenEmbedding_of_le i.le).continuous.tendsto x).eventually he
  locality := by
    intro V g hg x
    obtain ⟨W, hxW, i, hW⟩ := hg x
    let y : W := ⟨x.val, hxW⟩
    obtain ⟨f, hf, he⟩ := hW y
    refine ⟨f, hf, ?_⟩
    have hm : Filter.map (fun z : W ↦ (⟨z.val, i.le z.property⟩ : V)) (𝓝 y) = 𝓝 x := by
      have hh := (Opens.isOpenEmbedding_of_le i.le).map_nhds_eq y
      have heq : (⟨y.val, i.le y.property⟩ : V) = x := Subtype.ext rfl
      change Filter.map (fun z : W ↦ (⟨z.val, i.le z.property⟩ : V)) (𝓝 y) =
        𝓝 (⟨y.val, i.le y.property⟩ : V) at hh
      rw [← heq]
      exact hh
    rw [← hm, eventually_map]
    exact he
  zero_mem := by
    intro V x
    exact ⟨fun _ ↦ 0, contMDiffAt_const, Eventually.of_forall fun _ ↦ rfl⟩
  add_mem := by
    intro V g h hg hh x
    obtain ⟨f, hf, he⟩ := hg x
    obtain ⟨k, hk, hke⟩ := hh x
    refine ⟨fun z ↦ f z + k z, hf.add hk, ?_⟩
    filter_upwards [he, hke] with y hy hky
    change g y + h y = _
    rw [hy, hky]
  neg_mem := by
    intro V g hg x
    obtain ⟨f, hf, he⟩ := hg x
    refine ⟨fun z ↦ -f z, hf.neg, ?_⟩
    filter_upwards [he] with y hy
    change -g y = _
    rw [hy]

end ComplexGeometry
