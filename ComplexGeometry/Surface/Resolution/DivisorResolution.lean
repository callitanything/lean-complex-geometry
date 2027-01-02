module

import ComplexGeometry.Surface.Resolution.ResolutionSequence
public import ComplexGeometry.Divisor.Multiplicity.SmoothSupportAt
public import ComplexGeometry.Surface.Adjunction.SequenceAdjunction
import ComplexGeometry.LineBundle.Section.FiniteMultiplicity
import ComplexGeometry.Surface.Resolution.ResolveMaximum

/-!
# Resolution of the support of an effective divisor on a complex surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open PointBlowup
universe u

namespace LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  {ι : Type u} {L : LineCocycle E X ι} {s : L.sections} {K : Set X}
  (d : Module.finrank ℂ E = 2)

include d

/-- Resolve above a neighborhood of any compact set. The composite
is proper and holomorphic by `IsStrictTransformSequence.isBlowdownSequence`.
It is an isomorphism off the singular points of the support in that set. -/
theorem exists_resolutionOn (hK : IsCompact K)
    (hd : ∀ x ∈ K, L.multiplicityAt s x ≠ ⊤) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : T2Space Y)
      (κ : Type u) (A : LineCocycle E Y κ) (t : A.sections) (m : List ℕ) (p : Y → X),
      IsStrictTransformSequence s t m p ∧ (∀ k ∈ m, 2 ≤ k) ∧
      (∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ ∀ y, p y ∈ V → HasSmoothSupportAt t y) ∧
      ∀ y, p y ∉ {x ∈ K | ¬ HasSmoothSupportAt s x} →
        IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p y ∧
        (∀ z, p z = p y → z = y) ∧ (t.val y = 0 ↔ s.val (p y) = 0) := by
  let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Module.finrank_prod,d])
  obtain ⟨Y,_,_,_,_,κ,A,t,m,p,hp,hm,ht,hu⟩ := (hasSmoothStrictTransformOn e hK hd).exists_sequence e
  refine ⟨Y,_,_,_,_,κ,A,t,m,p,hp,hm,?_,hu⟩
  have hc := hp.isBlowdownSequence.isModificationOffFinite.proper.isClosedMap _
    (isOpen_hasSmoothSupportAt t).isClosed_compl
  refine ⟨_,hc.isOpen_compl,?_,?_⟩
  · rintro x hx ⟨y,hy,rfl⟩
    exact hy (ht y hx)
  · exact fun y hy ↦ of_not_not fun hn ↦ hy ⟨y,hn,rfl⟩

variable [CompactSpace X]

/-- On a compact surface the resolution uses finitely many point
blow-ups. The support becomes smooth, with no reduction of the section. -/
theorem exists_resolution (hd : Dense {x | s.val x ≠ 0}) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : T2Space Y)
      (κ : Type u) (A : LineCocycle E Y κ) (t : A.sections) (m : List ℕ) (p : Y → X),
      IsStrictTransformSequence s t m p ∧ (∀ k ∈ m, 2 ≤ k) ∧
      IsSmoothHypersurface ℂ E {y | t.val y = 0} ∧
      ∀ y, HasSmoothSupportAt s (p y) →
        IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p y ∧
        (∀ z, p z = p y → z = y) ∧ (t.val y = 0 ↔ s.val (p y) = 0) := by
  obtain ⟨Y,_,_,_,_,κ,A,t,m,p,hp,hm,⟨V,_,hV,ht⟩,hu⟩ :=
    exists_resolutionOn (s := s) d isCompact_univ (fun x _ ↦ multiplicityAt_ne_top_of_dense hd x)
  refine ⟨Y,_,_,_,_,κ,A,t,m,p,hp,hm,?_,fun y hy ↦ hu y (fun h ↦ h.2 hy)⟩
  exact (isSmoothHypersurface_iff_hasSmoothSupportAt t).mpr fun y ↦ ht y (hV (mem_univ _))

theorem hasSmoothStrictTransform (hd : Dense {x | s.val x ≠ 0}) :
    HasSmoothStrictTransform s := by
  obtain ⟨Y,_,_,_,_,κ,A,t,m,p,hp,hm,ht,_⟩ := exists_resolution d hd
  exact ⟨Y,_,_,_,_,κ,A,t,m,p,hp,hm,ht⟩

end LineCocycle

end ComplexGeometry
