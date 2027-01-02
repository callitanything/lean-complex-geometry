module

import ComplexGeometry.Surface.Inoue.Upper.Family.PatchRestriction
import ComplexGeometry.Manifold.Chart.SimplyConnectedChart
public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealUpperAffine
public import ComplexGeometry.Surface.Inoue.Upper.Family.Patch
import ComplexGeometry.Surface.Inoue.Upper.Transition

/-!
# Local comparisons on arbitrary intersections of parameter patches
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {B X E I : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace I] [ChartedSpace I X] {C : ModelWithCorners ℂ E I} {π : C(X, B)}

local notation "J" => (ModelWithCorners.prod 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ))

open Filter
open scoped Topology

namespace UpperPatch

variable (P Q : UpperPatch C π)
variable {Z : Type*} [TopologicalSpace Z] {z : Z}

theorem local_restriction {V : Opens B} (h : V ≤ P.base)
    {u : Z → InouePlane × P.base} (hu : ContinuousAt u z) (hv : (u z).2.val ∈ V) :
    ∃ f : Z → InouePlane × V, ContinuousAt f z ∧
      (∀ y, (f y).1 = (u y).1) ∧ P.includeBase h ∘ f =ᶠ[𝓝 z] u := by
  classical
  let b : Z → B := fun y ↦ (u y).2.val
  let c : Z → V := fun y ↦ if hy : b y ∈ V then ⟨_, hy⟩ else ⟨_, hv⟩
  have hb : ContinuousAt b z := continuous_subtypeVal.continuousAt.comp hu.snd
  have he : Subtype.val ∘ c =ᶠ[𝓝 z] b := by
    filter_upwards [hb.preimage_mem_nhds (V.isOpen.mem_nhds hv)] with y hy
    simp only [comp_apply, c, dite_eq_left (show b y ∈ V from hy)]
  have hc : ContinuousAt c z := tendsto_subtype_rng.mpr
    (show ContinuousAt (Subtype.val ∘ c) z from hb.congr_of_eventuallyEq he)
  refine ⟨fun y ↦ ((u y).1, c y), hu.fst.prodMk hc, fun _ ↦ rfl, ?_⟩
  filter_upwards [he] with y hy
  exact Prod.ext rfl (Subtype.ext hy)

variable [IsManifold 𝓘(ℂ, ℂ) ∞ B]

theorem affine_germ {u : Z → InouePlane × P.base} {v : Z → InouePlane × Q.base}
    (hu : ContinuousAt u z) (hv : ContinuousAt v z) (he : P.p ∘ u =ᶠ[𝓝 z] Q.p ∘ v) :
    ∃ g : RealUpperAffine, ∀ᶠ y in 𝓝 z, (v y).1.val.1 = g.act (u y).1.val.1 := by
  have he' : P.p (u z) = Q.p (v z) := he.eq_of_nhds
  have hc : π (P.p (u z)) ∈ (P.base : Set B) ∩ Q.base :=
    ⟨P.mem _, by rw [he']; exact Q.mem _⟩
  obtain ⟨V, hb, hV, hsc⟩ := exists_simplyConnected_open
    (P.base.isOpen.inter Q.base.isOpen) hc
  have hP : V ≤ P.base := hV.trans inter_subset_left
  have hQ : V ≤ Q.base := hV.trans inter_subset_right
  obtain ⟨f, hf, h₁, hf'⟩ := P.local_restriction hP hu (by rwa [P.over] at hb)
  obtain ⟨k, hk, h₂, hk'⟩ := Q.local_restriction hQ hv (by rwa [he', Q.over] at hb)
  have hpk : (P.restrict hP).cover ∘ f =ᶠ[𝓝 z] (Q.restrict hQ).cover ∘ k := by
    filter_upwards [he, hf', hk'] with y hy hy₁ hy₂
    apply Subtype.ext
    change P.p ((P.includeBase hP ∘ f) y) = Q.p ((Q.includeBase hQ ∘ k) y)
    rw [hy₁, hy₂]
    exact hy
  have : SimplyConnectedSpace (P.restrict hP).base := hsc
  have : LocallyPathConnectedSpace (P.restrict hP).base :=
    ChartedSpace.locallyPathConnectedSpace ℂ V
  obtain ⟨a, b, ha, hab⟩ := (P.restrict hP).isUpperFamilyCover.affine_germ
    (Q.restrict hQ).isUpperFamilyCover hf hk hpk
  refine ⟨⟨a, b, ha⟩, ?_⟩
  filter_upwards [hab] with y hy
  rw [← h₁, ← h₂]
  exact hy

end UpperPatch

end ComplexGeometry
