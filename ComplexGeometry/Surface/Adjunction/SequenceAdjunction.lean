module

import ComplexGeometry.Surface.Adjunction.SequenceGenus
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Surface.Adjunction.SmoothCover
public import ComplexGeometry.Surface.Blowup.Transform.StrictSequence
import ComplexGeometry.Surface.Adjunction.DivisorRiemannRoch

/-!
# Adjunction on the original surface from an embedded resolution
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

variable [CompactSpace X] (d : finrank ℂ E = 2)
  (h : IsStrictTransformSequence s t m p) (hd : Dense {x | s.val x ≠ 0})
  (hc : HasSmoothCurveCover E {y | t.val y = 0})

include h hd hc

theorem arithmeticGenus_adjunction :
    2 * arithmeticGenus s - 2 =
      (canonicalLine E X).intersectionNumber d L + L.intersectionNumber d L :=
  arithmeticGenus_adjunction_of_mem d hd (h.mem_riemannRochSubgroup d hd hc)

theorem moduleEulerChar_divisorModule {ν : Type*} (B : LineCocycle E X ν) :
    moduleEulerChar (divisorModule s B) = B.intersectionNumber d L + 1 - arithmeticGenus s :=
  moduleEulerChar_divisorModule_eq_intersection_of_mem d B hd
    (h.mem_riemannRochSubgroup d hd hc)

theorem surfaceRiemannRoch :
    2 * (L.holomorphicEulerChar - structureEulerChar E X) =
      L.intersectionNumber d L - (canonicalLine E X).intersectionNumber d L :=
  L.surfaceRiemannRoch_of_mem d (h.mem_riemannRochSubgroup d hd hc)

end IsStrictTransformSequence

/-- A finite sequence ending with smooth support. Repeated components
of the final divisor are allowed. The list records the multiplicities
of the actual sections and counts each center once. -/
def LineCocycle.HasSmoothStrictTransform (s : L.sections) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : T2Space Y)
      (κ : Type u) (K : LineCocycle E Y κ) (t : K.sections) (m : List ℕ) (p : Y → X),
    IsStrictTransformSequence s t m p ∧ (∀ k ∈ m, 2 ≤ k) ∧
    IsSmoothHypersurface ℂ E {y | t.val y = 0}

namespace LineCocycle.HasSmoothStrictTransform

theorem of_smooth (hs : IsSmoothHypersurface ℂ E {x | s.val x = 0}) :
    HasSmoothStrictTransform s :=
  ⟨X,_,_,_,_,ι,L,s,[],id,.refl _,by simp,hs⟩

theorem of_blowup (e : E ≃L[ℂ] ℂ × ℂ) (a : X) (hs : L.multiplicityAt s a ≠ ⊤)
    (ha : 2 ≤ (L.multiplicityAt s a).toNat)
    (h : HasSmoothStrictTransform (strictTransform e a s hs)) :
    HasSmoothStrictTransform s := by
  obtain ⟨Y,_,_,_,_,κ,K,t,m,p,ht,hn,hc⟩ := h
  refine ⟨Y,_,_,_,_,κ,K,t,_,_,.cons e a hs ht,?_,hc⟩
  simpa only [List.forall_mem_cons] using And.intro ha hn

theorem mem_riemannRochSubgroup [CompactSpace X]
    (h : HasSmoothStrictTransform s) (d : finrank ℂ E = 2) (hd : Dense {x | s.val x ≠ 0}) :
    L.picardClass ∈ PicardGroup.riemannRochSubgroup d := by
  obtain ⟨Y,_,_,_,_,κ,K,t,m,p,ht,_,hc⟩ := h
  have := ht.isBlowdownSequence.isModificationOffFinite.proper.isCompact_preimage isCompact_univ
  let : CompactSpace Y := isCompact_univ_iff.mp (by simpa using this)
  exact ht.mem_riemannRochSubgroup d hd hc.hasSmoothCurveCover

end LineCocycle.HasSmoothStrictTransform

end ComplexGeometry
