module

import ComplexGeometry.Surface.Blowup.Chart.AdaptedBlowup
public import ComplexGeometry.Surface.Blowup.PointBlowupCharts
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import ComplexGeometry.Surface.Resolution.Equation.PlaneInverse

/-!
# Surface coordinates with prescribed vertical direction
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace PointBlowup

theorem exists_direction_change (c : Bool) (b : ℂ) :
    ∃ F : ℂ × ℂ → ℂ × ℂ, IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ F 0 ∧
      F 0 = 0 ∧ ∀ t : ℂ, F (0,t) = model c (t,b) := by
  cases c
  · let F : ℂ × ℂ → ℂ × ℂ := fun p ↦ (p.2,p.1+p.2*b)
    let G : ℂ × ℂ → ℂ × ℂ := fun p ↦ (p.2-p.1*b,p.1)
    refine ⟨F,isLocalDiffeomorphAt_plane_of_leftInverse (g := G)
      (analyticAt_snd.prod (analyticAt_fst.add (analyticAt_snd.mul analyticAt_const)))
      ((analyticAt_snd.sub (analyticAt_fst.mul analyticAt_const)).prod analyticAt_fst)
      (Eventually.of_forall fun p ↦ ?_),by simp [F,Prod.ext_iff],fun t ↦ by simp [F,model]⟩
    simp [G,F]
  · let F : ℂ × ℂ → ℂ × ℂ := fun p ↦ (p.1+p.2*b,p.2)
    let G : ℂ × ℂ → ℂ × ℂ := fun p ↦ (p.1-p.2*b,p.2)
    refine ⟨F,isLocalDiffeomorphAt_plane_of_leftInverse (g := G)
      ((analyticAt_fst.add (analyticAt_snd.mul analyticAt_const)).prod analyticAt_snd)
      ((analyticAt_fst.sub (analyticAt_snd.mul analyticAt_const)).prod analyticAt_snd)
      (Eventually.of_forall fun p ↦ ?_),by simp [F,Prod.ext_iff],fun t ↦ by simp [F,model]⟩
    simp [G,F]

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [IsManifold 𝓘(ℂ,E) ∞ X]

/-- A vertical line through the origin lifts transversely through
the prescribed point of the exceptional curve. -/
theorem exists_direction_chart {p : PointBlowup e a} (hp : blowdown e a p = a) :
    ∃ (φ : ℂ × ℂ → X) (c : Bool) (b : ℂ),
      IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,E) ∞ φ 0 ∧ φ 0 = a ∧
      (0,b) ∈ (coord e a c).target ∧ (coord e a c).symm (0,b) = p ∧
      ∀ t : ℂ, φ (0,t) = blowdown e a ((coord e a c).symm (t,b)) := by
  obtain ⟨c,b,hb,he⟩ := exists_exceptional_chart e a hp
  obtain ⟨F,hF,h0,hv⟩ := exists_direction_change c b
  refine ⟨(centeredChart e a).symm ∘ F,c,b,hF.comp 𝓘(ℂ,E) X ?_,?_,hb,he,?_⟩
  · rw [h0]
    exact isLocalDiffeomorphAt_centeredChart_symm e a
  · rw [comp_apply,h0,centeredChart_symm_zero]
  · intro t
    rw [comp_apply,hv]
    exact (base_coord_symm e a c (t,b)).symm

/-- The translation used to center a plane equation is a local
biholomorphism even when the translating function is given only as a germ. -/
theorem isLocalDiffeomorphAt_verticalTranslation {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) :
    IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞
      (fun p : ℂ × ℂ ↦ (p.1,u p.1 + p.2)) 0 := by
  apply isLocalDiffeomorphAt_plane_of_leftInverse
    (g := fun q ↦ (q.1,q.2 - u q.1))
    (analyticAt_fst.prod ((hu.comp_of_eq analyticAt_fst rfl).add analyticAt_snd))
    (analyticAt_fst.prod (analyticAt_snd.sub (hu.comp_of_eq analyticAt_fst rfl)))
  exact Eventually.of_forall fun p ↦ by simp

end PointBlowup

end ComplexGeometry
