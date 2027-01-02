module

import ComplexGeometry.Fibration.Stein.ConnectedDiscRoot
import ComplexGeometry.Manifold.Open.OpenRestriction
import ComplexGeometry.Topology.Map.Components.ConnectedClopenPart
import ComplexGeometry.Topology.Map.Compact.ProperImage
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import ComplexGeometry.Topology.Map.Components.ClopenTube

/-!
# Taking a root of a local parameter on an isolated part of a proper tube
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Topology Metric

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

variable {p : X → B} {U : Opens X} {V : Opens B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : (U : Set X) ⊆ p ⁻¹' (V : Set B))
  {t : B → ℂ} (ht : ∀ y ∈ V, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ∞ t y)

include hp hs ht

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem surjective_mfderiv_on_part (y : U)
    (hd : Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p y.val)) :
    Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (fun z : U ↦ t (p z.val)) y) := by
  have hv := isLocalDiffeomorph_subtypeVal (𝕜 := ℂ) (E := E) U y
  have hw := ht _ (hs y.property)
  change Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (t ∘ (p ∘ Subtype.val)) y)
  rw [mfderiv_comp y (hw.mdifferentiableAt (by simp))
      (((hp.comp contMDiff_subtypeVal) y).mdifferentiableAt (by simp)),
    mfderiv_comp y ((hp _).mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))]
  exact (hw.mfderivToContinuousLinearEquiv (by simp)).surjective.comp
    (hd.comp (hv.mfderivToContinuousLinearEquiv (by simp)).surjective)

theorem exists_root_on_part [T2Space X] [PreconnectedSpace V]
    (hpr : IsProperMap p) (ho : IsOpenMap p) {x : X} (hx : x ∈ U)
    (hc : IsClopen ((Subtype.val : fiberTube hpr.continuous V → X) ⁻¹' (U : Set X)))
    (he : (U : Set X) ∩ p ⁻¹' {p x} = connectedComponentIn (p ⁻¹' {p x}) x)
    (hd : ∀ y, p y ∈ V → p y ≠ p x → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p y))
    (ht0 : t (p x) = 0) (hi : IsOpenEmbedding (fun z : V ↦ t z.val))
    (hr : range (fun z : V ↦ t z.val) = ball (0 : ℂ) 1) :
    ∃ (n : ℕ) (F : U → ℂ), 0 < n ∧ ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ F ∧
      (∀ y, F y ^ n = t (p y.val)) ∧ range F = ball (0 : ℂ) 1 ∧
      ∀ w, IsPreconnected (F ⁻¹' {w}) := by
  obtain ⟨hconn,hsurj⟩ := connected_clopen_part hs hx hpr ho hc he
  let q : U → V := MapsTo.restrict p U V (show MapsTo p U V from hs)
  let i := fun z : V ↦ t z.val
  let f : U → ℂ := i ∘ q
  have hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f := by
    change ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (t ∘ p ∘ (Subtype.val : U → X))
    exact fun y ↦ (ht _ (hs y.property)).contMDiffAt.comp y ((hp.comp contMDiff_subtypeVal) y)
  have hr' : range f = ball (0 : ℂ) 1 := by
    rw [show f = i ∘ q from rfl,range_comp,hsurj.range_eq,image_univ]; exact hr
  have hp' : IsProperMap (rangeFactorization f) :=
    isProperMap_rangeFactorization_comp (isProperMap_clopen_part hpr.continuous hs hc hpr)
      hi.isEmbedding
  have hz : f ⁻¹' {0} = q ⁻¹' {(⟨p x,hs hx⟩ : V)} := by
    ext y
    change i (q y) = 0 ↔ q y = ⟨p x,hs hx⟩
    rw [← ht0]
    exact ⟨fun h ↦ (show Injective i from hi.injective) h, fun h ↦ congrArg i h⟩
  refine UpperDisc.exists_connected_root hf hr' hp' (hz.symm ▸ isConnected_central_part hs hx he) ?_
  intro y hy
  refine surjective_mfderiv_on_part hp hs ht y (hd _ (hs y.property) ?_)
  intro h
  apply hy
  rwa [h]

end ComplexGeometry
