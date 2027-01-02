module

import ComplexGeometry.LineBundle.Section.ScalarSection
import ComplexGeometry.LineBundle.Morphism.DivisibilityOn
public import ComplexGeometry.LineBundle.Morphism.Divisibility

/-!
# Detecting a line map by the image of a frame

The target section need only generate its space of sections. It may
have zeros.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  {κ : Type*} {K : LineCocycle E M κ} {s : K.sections}

theorem dividesSection_smul_frame (hs : ∀ x, s.val x ≠ 0) (T : HolomorphicFunction E M)
    (u : L.sections) : DividesSection (T • s) (T • u) := by
  obtain ⟨a, ha⟩ := dividesSection_of_nowhere_zero hs u
  refine ⟨a, ?_⟩
  apply Subtype.ext
  funext x
  have hh := congrFun (congrArg Subtype.val ha) x
  simp only [Hom.mapSections_apply] at hh ⊢
  simp only [sections_smul_apply]
  rw [← hh]
  ring

theorem Hom.mapSections_eq_of_smul (a : K.Hom L) (hd : Dense {x | T x ≠ 0})
    (he : a.mapSections (T • s) = T • u) : a.mapSections s = u := by
  apply smul_injective_of_dense hd
  apply Subtype.ext
  funext x
  have hh := congrFun (congrArg Subtype.val he) x
  simp only [sections_smul_apply, Hom.mapSections_apply] at hh ⊢
  linear_combination hh

theorem Hom.bijective_mapSections_of_frame (a : K.Hom L) (hs : ∀ x, s.val x ≠ 0)
    (he : a.mapSections s = u)
    (hg : Bijective (fun f : HolomorphicFunction E M ↦ f • u)) :
    Bijective a.mapSections := by
  have hcomp : (fun f : HolomorphicFunction E M ↦
      a.mapSections ((K.frameEquiv s hs) f)) = (fun f ↦ f • u) := by
    funext f
    apply Subtype.ext
    funext x
    have hh := congrFun (congrArg Subtype.val he) x
    simp only [Hom.mapSections_apply, sections_smul_apply] at hh ⊢
    change a.val x * (f x * s.val x) = f x * u.val x
    rw [← hh]
    ring
  have hb : Bijective (fun f : HolomorphicFunction E M ↦
      a.mapSections ((K.frameEquiv s hs) f)) := by rwa [hcomp]
  exact ((K.frameEquiv s hs).bijective.of_comp_iff a.mapSections).mp hb

end ComplexGeometry.LineCocycle
