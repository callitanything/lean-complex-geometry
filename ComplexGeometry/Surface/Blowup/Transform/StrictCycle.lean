module

public import ComplexGeometry.Surface.Blowup.Transform.StrictSequence
public import ComplexGeometry.Surface.Intersection.Cycle.Basic
import ComplexGeometry.Surface.Blowup.Numerical.Cycle
import ComplexGeometry.Surface.Blowup.Transform.StrictGenus
import ComplexGeometry.Surface.Intersection.Cycle.CycleFiber
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Finite maps on the strict transforms and transport of intersection cycles
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle PointBlowup Module
universe u

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  {ι κ : Type u} {L : LineCocycle E X ι} {K : LineCocycle E Y κ}
  {s : L.sections} {t : K.sections} {m : List ℕ} {p : Y → X}

namespace IsStrictTransformSequence

/-- Although the modification has exceptional curves, the restriction to
the strict transform has finite fibers. -/
theorem finite_over (h : IsStrictTransformSequence s t m p)
    {S : Set X} (hs : S.Finite) : (p ⁻¹' S ∩ {y | t.val y = 0}).Finite := by
  induction h with
  | refl => exact hs.inter_of_left _
  | @cons X Y _ _ _ _ _ _ _ _ _ _ L K s t m e a ha q k ih =>
    have hh := finite_preimage_strictTransform e a ha hs
    apply (ih hh).subset
    rintro y ⟨hy,hz⟩
    have hu : q y ∈ q '' {z | t.val z = 0} := ⟨y,hz,rfl⟩
    rw [k.image_zeroSet] at hu
    exact ⟨⟨hy,hu⟩,hz⟩

variable {ν : Type*} {A : LineCocycle E X ν} {v : A.sections}

theorem finite_commonZeros (h : IsStrictTransformSequence s t m p)
    (hf : (commonZeros s v).Finite) :
    (commonZeros t (A.pullbackSections h.isBlowdownSequence.holomorphic v)).Finite := by
  apply (h.finite_over hf).subset
  rintro y ⟨hy,hv⟩
  have hu : p y ∈ p '' {z | t.val z = 0} := ⟨y,hy,rfl⟩
  rw [h.image_zeroSet] at hu
  exact ⟨⟨hu,hv⟩,hy⟩

variable [hx : CompactSpace X]

theorem mapDomain_intersectionCycle (h : IsStrictTransformSequence s t m p)
    (hs : Dense {x | s.val x ≠ 0}) (hf : (commonZeros s v).Finite) :
    (intersectionCycle (h.finite_commonZeros hf)).mapDomain p = intersectionCycle hf := by
  induction h generalizing hx ν with
  | refl =>
    rw [Finsupp.mapDomain_id]
    rfl
  | cons e a ha k ih =>
    rw [Finsupp.mapDomain_comp]
    have ht := finite_commonZeros_strict_total e a ha hf
    have hh := ih (dense_ne_zero_strictTransform e a _ ha hs) ht
    exact (congrArg (Finsupp.mapDomain (blowdown e a)) hh).trans
      (mapDomain_intersectionCycle_strict_total e a ha hs hf)

theorem localIntersection_eq_sum (h : IsStrictTransformSequence s t m p)
    (hs : Dense {x | s.val x ≠ 0}) (hf : (commonZeros s v).Finite) (x : X) :
    (localIntersection s v x : ℤ) =
      ∑ᶠ y ∈ p ⁻¹' {x},
        (localIntersection t (A.pullbackSections h.isBlowdownSequence.holomorphic v) y : ℤ) := by
  have he := DFunLike.congr_fun (h.mapDomain_intersectionCycle hs hf) x
  rw [mapDomain_eq_sum_fiber,intersectionCycle_apply] at he
  exact he.symm

end IsStrictTransformSequence

end ComplexGeometry
