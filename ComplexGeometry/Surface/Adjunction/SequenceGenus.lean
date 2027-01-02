module

public import ComplexGeometry.Surface.Blowup.Transform.StrictSequence
public import ComplexGeometry.Surface.Adjunction.SmoothCover
public import ComplexGeometry.Divisor.Structure.DivisorEuler
import ComplexGeometry.Surface.Blowup.Numerical.RiemannRoch
import ComplexGeometry.Surface.Blowup.Transform.StrictGenus

/-!
# Arithmetic genus under successive point blow-ups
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

theorem append {Z : Type} [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℂ,E) ∞ Z]
    [T2Space Z] {ν : Type u} {M : LineCocycle E Z ν} {v : M.sections} {n : List ℕ} {q : Z → Y}
    (h : IsStrictTransformSequence s t m p) (k : IsStrictTransformSequence t v n q) :
    IsStrictTransformSequence s v (m ++ n) (p ∘ q) := by
  induction h with
  | refl => exact k
  | cons e a ha _ ih => exact .cons e a ha (ih k)

variable [hx : CompactSpace X]

theorem arithmeticGenus_eq (h : IsStrictTransformSequence s t m p)
    (hd : Dense {x | s.val x ≠ 0}) :
    2 * arithmeticGenus s =
      2 * arithmeticGenus t + (m.map fun (n : ℕ) ↦ (n : ℤ)*(n-1)).sum := by
  induction h generalizing hx with
  | refl => simp
  | cons e a ha _ ih =>
    have he := arithmeticGenus_strictTransform e a _ ha hd
    have hh := ih (dense_ne_zero_strictTransform e a _ ha hd)
    rw [List.map_cons,List.sum_cons]
    omega

theorem arithmeticGenus_le (h : IsStrictTransformSequence s t m p)
    (hd : Dense {x | s.val x ≠ 0}) : arithmeticGenus t ≤ arithmeticGenus s := by
  have hn : 0 ≤ (m.map fun (n : ℕ) ↦ (n : ℤ)*(n-1)).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hx
    cases n with
    | zero => simp
    | succ n => rw [Nat.cast_succ,add_sub_cancel_right]; positivity
  have he := h.arithmeticGenus_eq hd
  omega

theorem mem_riemannRochSubgroup (h : IsStrictTransformSequence s t m p)
    (d : finrank ℂ E = 2) (hd : Dense {x | s.val x ≠ 0})
    (hc : HasSmoothCurveCover E {y | t.val y = 0}) :
    L.picardClass ∈ PicardGroup.riemannRochSubgroup d := by
  induction h generalizing hx with
  | refl => exact mem_riemannRochSubgroup_of_smooth_cover d hd hc
  | cons e a ha _ ih =>
    exact mem_riemannRochSubgroup_of_transformLine e a _ (n := _)
      (ih (dense_ne_zero_strictTransform e a _ ha hd) hc)

end IsStrictTransformSequence

end ComplexGeometry
