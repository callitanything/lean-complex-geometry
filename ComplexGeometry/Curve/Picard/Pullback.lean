module

import ComplexGeometry.Curve.LinearSeries.Pullback
public import ComplexGeometry.LineBundle.Picard.Pullback
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The Picard group of the base curve under pullback

A trivialization descends as a section. Its nonvanishing descends by
surjectivity on points. This also detects equality and order of classes.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}

variable (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {ι : Type*} (L : LineCocycle ℂ B ι)

variable (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))

include hp ho hs hpr hconn

/-- For a proper open holomorphic surjection to a curve with preconnected regular fibers, a line
is trivial exactly when its pullback is trivial. -/
theorem LineCocycle.isTrivial_pullback_curve_iff :
    (L.pullback hp).IsTrivial ↔ L.IsTrivial := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨s, hs'⟩ := (L.bijective_pullbackSections_curve hp ho hs hpr hconn).surjective t
    refine ⟨s, ?_⟩
    intro b
    obtain ⟨x, rfl⟩ := hs b
    have he := congrFun (congrArg Subtype.val hs') x
    exact fun hz ↦ ht x (he ▸ hz)
  · rintro ⟨s, hs'⟩
    exact ⟨L.pullbackSections hp s, fun x ↦ hs' (p x)⟩

/-- Pullback on Picard groups is injective for a proper open holomorphic surjection to a curve
with preconnected regular fibers. -/
theorem PicardGroup.injective_pullback_curve : Injective (PicardGroup.pullback hp) := by
  apply (injective_iff_map_eq_one (PicardGroup.pullback hp)).mpr
  intro a ha
  obtain ⟨K, rfl⟩ := PicardGroup.exists_presentation a
  rw [PicardGroup.pullback_picardClass, LineCocycle.picardClass_eq_one_iff] at ha
  exact (LineCocycle.picardClass_eq_one_iff K).mpr
    ((K.isTrivial_pullback_curve_iff hp ho hs hpr hconn).mp ha)

/-- Pullback preserves the order of a line class for a proper open holomorphic surjection to a
curve with preconnected regular fibers. -/
theorem LineCocycle.orderOf_pullback_curve :
    orderOf (L.pullback hp).picardClass = orderOf L.picardClass := by
  simpa only [PicardGroup.pullback_picardClass] using
    orderOf_injective (PicardGroup.pullback hp) (PicardGroup.injective_pullback_curve hp ho hs hpr hconn)
      L.picardClass

end ComplexGeometry
