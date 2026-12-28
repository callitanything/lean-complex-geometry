module

public import ComplexGeometry.Manifold.Immersion.ImmersionFunctions
public import ComplexGeometry.LineBundle.Pullback.PullbackUnit
public import ComplexGeometry.LineBundle.Frame.LocalFrame

/-!
# Local extension of holomorphic line bundle sections from an embedded submanifold
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

namespace LineCocycle

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M}

variable {κ : Type*} (K : LineCocycle E M κ) (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ B]

theorem exists_extension_pullbackOn (he : Topology.IsEmbedding i)
    {b : B} (hd : Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i b))
    {U : Opens M} (hx : i b ∈ U) (s : (K.pullback hi).sectionsOn (fibreTube hi.continuous U)) :
    ∃ (V : Opens M) (h : V ≤ U), i b ∈ V ∧
      ∃ t : K.sectionsOn V, K.pullbackOn hi V t = (K.pullback hi).restrictSections
        (show fibreTube hi.continuous V ≤ fibreTube hi.continuous U from fun _ hz ↦ h hz) s := by
  let j := K.indexAt (i b)
  let D := U ⊓ K.domain j
  have hD : D ≤ U := inf_le_left
  have hj : D ≤ K.domain j := inf_le_right
  have hb : i b ∈ D := ⟨hx,K.mem_domain _⟩
  let W := fibreTube hi.continuous D
  have hw : W ≤ fibreTube hi.continuous U := fun _ hz ↦ hD hz
  have hwj : W ≤ (K.pullback hi).domain j := fun _ hz ↦ hj hz
  let f := (K.pullback hi).localCoeffEquiv hwj ((K.pullback hi).restrictSections hw s)
  obtain ⟨V,hV,hxV,g,hg⟩ := exists_extension_of_immersion hi he hd hb (W := W) hb f
  let t := (K.localCoeffEquiv (hV.trans hj)).symm g
  refine ⟨V,hV.trans hD,hxV,t,?_⟩
  apply Subtype.ext
  funext y
  let z := tubeProjection hi.continuous V y
  let w : W := ⟨y.val,hV y.property⟩
  have heq : K.localCoeffEquiv (hV.trans hj) t z =
      (K.pullback hi).localCoeffEquiv hwj ((K.pullback hi).restrictSections hw s) w := by
    unfold t
    rw [LinearEquiv.apply_symm_apply]
    exact hg w y.property
  rw [localCoeffEquiv_apply, localCoeffEquiv_apply] at heq
  exact mul_left_cancel₀ (K.factor_ne_zero (K.mem_domain z.val) (hj (hV z.property))) heq

end LineCocycle

end ComplexGeometry
