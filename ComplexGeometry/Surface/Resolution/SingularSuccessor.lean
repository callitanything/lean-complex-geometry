module

public import ComplexGeometry.Surface.Resolution.MaximalMultiplicity
import ComplexGeometry.Surface.Resolution.Equation.ContactDrop
import ComplexGeometry.Surface.Resolution.Multiplicity.MultiplicityBound
public import ComplexGeometry.Surface.Blowup.Transform.StrictTransform
import ComplexGeometry.Surface.Blowup.Transform.TransformOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Points of maximal multiplicity after a single blow-up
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

variable {n : ℕ} {p q : PointBlowup e a}

theorem singularLocusGE_of_ne (hp : blowdown e a p ≠ a)
    (h : p ∈ singularLocusGE (strictTransform e a s hs) n) :
    blowdown e a p ∈ singularLocusGE s n := by
  refine ⟨fun h' ↦ h.1 (smoothSupportAt_strictTransform_of_ne e a s hs hp h'),?_⟩
  rw [← multiplicityAt_strictTransform_of_ne e a s hs hp]
  exact h.2

theorem multiplicityAt_strictTransform_bound {K : Set X} (ha : L.multiplicityAt s a ≤ n)
    (hb : ∀ x ∈ K, ¬ HasSmoothSupportAt s x → L.multiplicityAt s x ≤ n) :
    ∀ y ∈ blowdown e a ⁻¹' K, ¬ HasSmoothSupportAt (strictTransform e a s hs) y →
      (strictTransformLine e a s).multiplicityAt (strictTransform e a s hs) y ≤ n := by
  intro y hyK hy
  by_cases hn : blowdown e a y = a
  · obtain ⟨b,rfl⟩ : y ∈ range (exceptional e a) := by rw [range_exceptional]; exact hn
    exact (multiplicityAt_exceptional_le e a s hs b).trans ha
  rw [multiplicityAt_strictTransform_of_ne e a s hs hn]
  exact hb _ hyK (fun h ↦ hy (smoothSupportAt_strictTransform_of_ne e a s hs hn h))

theorem eq_of_singularLocusGE_exceptional
    (ha : L.multiplicityAt s a = n)
    (hp : p ∈ singularLocusGE (strictTransform e a s hs) n) (hp' : blowdown e a p = a)
    (hq : q ∈ singularLocusGE (strictTransform e a s hs) n) (hq' : blowdown e a q = a) :
    q = p := by
  have hx : p ∈ range (exceptional e a) := by rw [range_exceptional]; exact hp'
  have hy : q ∈ range (exceptional e a) := by rw [range_exceptional]; exact hq'
  obtain ⟨b,rfl⟩ := hx
  obtain ⟨c,rfl⟩ := hy
  have he := (multiplicityAt_exceptional_le e a s hs b).antisymm (ha.le.trans hp.2)
  exact congrArg (exceptional e a) (eq_of_multiplicityAt_exceptional_eq e a s hs he
    ((multiplicityAt_pos _ _).mp (pos_of_not_hasSmoothSupportAt hq.1)))

/-- Every other point of maximal multiplicity comes from the old list. -/
theorem mem_image_of_singularLocusGE [DecidableEq (PointBlowup e a)] {T : Finset X}
    {K : Set X} (hT : ∀ x ∈ K ∩ singularLocusGE s n, x ≠ a → x ∈ T)
    (hp : p ∈ (blowdown e a ⁻¹' K) ∩ singularLocusGE (strictTransform e a s hs) n)
    (hp' : blowdown e a p ≠ a) :
    p ∈ T.image (lift e a) :=
  Finset.mem_image.mpr ⟨_,hT _ ⟨hp.1,singularLocusGE_of_ne e a s hs hp' hp.2⟩ hp',
    PointReplacement.lift_base hp'⟩

end PointBlowup

end ComplexGeometry
