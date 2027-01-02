module

import ComplexGeometry.Surface.Resolution.ResolveMaximum
public import ComplexGeometry.Surface.Resolution.ResolutionOn
import ComplexGeometry.LineBundle.Section.FiniteMultiplicity
import ComplexGeometry.Surface.Resolution.Equation.ContactDrop
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify

/-!
# Finiteness of the singular locus of the support on compact sets
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

open LineCocycle

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  {ι : Type*} {L : LineCocycle E X ι} (s : L.sections)
  (hs : L.multiplicityAt s a ≠ ⊤)

theorem smoothSupportAt_lift_iff {x : X} (hx : x ≠ a) :
    HasSmoothSupportAt (strictTransform e a s hs) (lift e a x) ↔ HasSmoothSupportAt s x := by
  refine ⟨fun h ↦ ?_,smoothSupportAt_strictTransform_of_ne e a s hs (p := lift e a x) hx⟩
  have hl := (awayDiffeomorph e a).symm.isLocalDiffeomorphAt _ _ _ (x := x) hx
  apply h.comap (g := lift e a) hl
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact (strictTransform_eq_zero_iff e a s hs (p := lift e a y) hy).symm

end PointBlowup

open PointBlowup
universe u

namespace LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  {ι : Type u} {L : LineCocycle E X ι} {s : L.sections} {K : Set X}
  (e : E ≃L[ℂ] ℂ × ℂ)

theorem HasSmoothStrictTransformOn.finite_singular
    (h : HasSmoothStrictTransformOn e s K) :
    {x ∈ K | ¬ HasSmoothSupportAt s x}.Finite := by
  induction h with
  | smooth h =>
    exact finite_empty.subset fun x hx ↦ (hx.2 (h x hx.1)).elim
  | step a ha hn hs hm tail ih =>
    refine ((ih.image (blowdown e a)).insert a).subset ?_
    intro x hx
    by_cases he : x = a
    · exact Or.inl he
    exact Or.inr ⟨lift e a x,⟨hx.1,mt (smoothSupportAt_lift_iff e a _ hs he).mp hx.2⟩,rfl⟩

include e in
theorem finite_nonsmoothSupport_on (hK : IsCompact K)
    (hd : ∀ x ∈ K, L.multiplicityAt s x ≠ ⊤) :
    {x ∈ K | ¬ HasSmoothSupportAt s x}.Finite :=
  (hasSmoothStrictTransformOn e hK hd).finite_singular e

include e in
theorem finite_nonsmoothSupport [CompactSpace X] (hd : Dense {x | s.val x ≠ 0}) :
    {x | ¬ HasSmoothSupportAt s x}.Finite := by
  simpa using finite_nonsmoothSupport_on (s := s) e isCompact_univ
    (fun y _ ↦ multiplicityAt_ne_top_of_dense hd y)

end LineCocycle

end ComplexGeometry
