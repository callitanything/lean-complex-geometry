module

public import ComplexGeometry.Fibration.DirectImage.Frame.DirectFrame
import ComplexGeometry.Divisor.Arc.ArcQuotient
import ComplexGeometry.LineBundle.Section.DenseRestriction
public import ComplexGeometry.Divisor.Multiplicity.MinimalCoefficient

/-!
# Extending a direct frame across one point

Use density on the base for uniqueness and density on the tube for
existence. The coefficient itself extends by minimality along one arc.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] {L : LineCocycle E M ι}
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) {b : B}
  {U V : Opens B} {c : ℂ → M} {s : L.sectionsOn (fiberTube hp.continuous U)}

theorem bijective_smul_of_punctured_frame (ho : IsOpenMap p)
    (hs : HasMinimalArcOrder hp.continuous s c) (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0)
    (h0 : p (c 0) = b) (hb : b ∈ U) (hm : Filter.map (p ∘ c) (𝓝[≠] 0) = 𝓝[≠] b)
    (i : V ≤ U) (hV : ∀ x ∈ U, x ≠ b → x ∈ V) (hVb : b ∉ V)
    (hf : IsDirectFrame hp (L.restrictSections (fiberTube_mono hp.continuous i) s)) :
    Bijective (fun g : HolomorphicFunction ℂ U ↦
      holomorphicPullback (contMDiff_tubeProjection hp U) g • s) := by
  classical
  have : (𝓝[≠] b).NeBot := by rw [← hm]; infer_instance
  have hdB : Dense {x : U | x.val ≠ b} :=
    (dense_compl_singleton b).preimage U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap
  have hdM : Dense {x : fiberTube hp.continuous U | p x.val ≠ b} := by
    exact ((dense_compl_singleton b).preimage ho).preimage
      (fiberTube hp.continuous U).isOpen.isOpenEmbedding_subtypeVal.isOpenMap
  have hdV : Dense {x : U | x.val ∈ V} := hdB.mono (by
    intro x hx
    exact hV x.val x.property hx)
  have hdTube : Dense {x : fiberTube hp.continuous U | x.val ∈ fiberTube hp.continuous V} :=
    hdM.mono (by intro x hx; exact hV (p x.val) x.property hx)
  have hinjB := injective_holomorphicRestrict_of_dense (E := ℂ) i hdV
  have hinjM := L.injective_restrictSections_of_dense (fiberTube_mono hp.continuous i) hdTube
  have hframe := hf (show V ≤ V from le_rfl)
  constructor
  · intro f g he
    apply hinjB
    apply hframe.injective
    apply Subtype.ext
    funext x
    have hh := congrFun (congrArg Subtype.val he) (Opens.inclusion (fiberTube_mono hp.continuous i) x)
    exact hh
  · intro t
    obtain ⟨f, hf'⟩ := hframe.surjective (L.restrictSections (fiberTube_mono hp.continuous i) t)
    have hsec : ∀ (x : fiberTube hp.continuous U) (y : V), p x.val = y.val →
        t.val x = f y * s.val x := by
      intro x y hxy
      have hxV : p x.val ∈ V := hxy ▸ y.property
      let z : fiberTube hp.continuous V := ⟨x.val, hxV⟩
      have hh := congrFun (congrArg Subtype.val hf') z
      change f ⟨p x.val, hxV⟩ * s.val x = t.val x at hh
      have hy : (⟨p x.val, hxV⟩ : V) = y := Subtype.ext hxy
      simpa only [hy] using hh.symm
    obtain ⟨g, hg⟩ := hs.extend_coefficient hc h0 hb hm i hV hVb t f hsec
    refine ⟨g, ?_⟩
    apply hinjM
    apply Subtype.ext
    funext z
    have hh := congrFun (congrArg Subtype.val hf') z
    have hg' := congrArg (fun k : HolomorphicFunction ℂ V ↦ k ⟨p z.val, z.property⟩) hg
    change g ⟨p z.val, i z.property⟩ = f ⟨p z.val, z.property⟩ at hg'
    change g ⟨p z.val, i z.property⟩ * s.val ⟨z.val, i z.property⟩ =
      t.val ⟨z.val, i z.property⟩
    rw [hg']
    exact hh

theorem isDirectFrame_of_minimal_arc_order [T1Space B] (ho : IsOpenMap p)
    (hs : HasMinimalArcOrder hp.continuous s c) (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0)
    (h0 : p (c 0) = b) (hm : Filter.map (p ∘ c) (𝓝[≠] 0) = 𝓝[≠] b)
    (hf : ∀ W : Opens B, ∀ i : W ≤ U, b ∉ W →
      IsDirectFrame hp (L.restrictSections (fiberTube_mono hp.continuous i) s)) :
    IsDirectFrame hp s := by
  intro W j
  by_cases hbW : b ∈ W
  · let V : Opens B := W ⊓ ⟨({b} : Set B)ᶜ, isOpen_compl_singleton⟩
    have i : V ≤ W := inf_le_left
    have hV : ∀ x ∈ W, x ≠ b → x ∈ V := by
      intro x hx hxb
      exact ⟨hx, hxb⟩
    have hVb : b ∉ V := by simp [V]
    have hmin : HasMinimalArcOrder hp.continuous
        (L.restrictSections (fiberTube_mono hp.continuous j) s) c :=
      hs.restrict j (by simpa only [h0] using hbW) hc.continuousAt
    have hframe : IsDirectFrame hp
        (L.restrictSections (fiberTube_mono hp.continuous i)
          (L.restrictSections (fiberTube_mono hp.continuous j) s)) := by
      simpa only [restrictSections_trans] using hf V (i.trans j) hVb
    exact bijective_smul_of_punctured_frame hp ho hmin hc h0 hbW hm i hV hVb hframe
  · exact (hf W j hbW) le_rfl

end ComplexGeometry.LineCocycle
