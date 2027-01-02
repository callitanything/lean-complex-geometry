module

import ComplexGeometry.Surface.Resolution.DivisorResolution
import ComplexGeometry.Surface.Blowup.Transform.StrictPairing
public import ComplexGeometry.Divisor.Multiplicity.SmoothSupportAt
public import ComplexGeometry.Surface.Blowup.Transform.StrictSequence
import ComplexGeometry.LineBundle.Section.FiniteMultiplicity

/-!
# Resolving the support of a curve with finitely many singular points
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle Module
universe u

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] {ι : Type u}
  {L : LineCocycle E X ι} {s : L.sections}

/-- A resolution by point blow-ups. The strict transform retains the multiplicities
of the divisor, while its support is a smooth, possibly disconnected curve. -/
structure CurveResolution (s : L.sections) where
  dimension : finrank ℂ E = 2
  dense : Dense {x | s.val x ≠ 0}
  Space : Type
  [topology : TopologicalSpace Space]
  [charts : ChartedSpace E Space]
  [manifold : IsManifold 𝓘(ℂ,E) ∞ Space]
  [hausdorff : T2Space Space]
  Index : Type u
  line : LineCocycle E Space Index
  strict : line.sections
  multiplicities : List ℕ
  projection : Space → X
  sequence : IsStrictTransformSequence s strict multiplicities projection
  centers : ∀ m ∈ multiplicities, 2 ≤ m
  smooth : IsSmoothHypersurface ℂ E {y | strict.val y = 0}
  outside : ∀ y, HasSmoothSupportAt s (projection y) →
    IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ projection y ∧
    (∀ z, projection z = projection y → z = y) ∧ (strict.val y = 0 ↔ s.val (projection y) = 0)

attribute [instance] CurveResolution.topology CurveResolution.charts
  CurveResolution.manifold CurveResolution.hausdorff

theorem nonempty_curveResolution_of_finite (d : finrank ℂ E = 2)
    (hd : Dense {x | s.val x ≠ 0}) (hf : {x | ¬ HasSmoothSupportAt s x}.Finite) :
    Nonempty (CurveResolution s) := by
  obtain ⟨Y,_,_,_,_,κ,A,t,m,p,hp,hm,⟨V,hV,hv,ht⟩,hu⟩ :=
    exists_resolutionOn (s := s) d hf.isCompact (fun x _ ↦ multiplicityAt_ne_top_of_dense hd x)
  have ho (y : Y) (hy : HasSmoothSupportAt s (p y)) := hu y (fun h ↦ h.2 hy)
  refine ⟨⟨d,hd,Y,κ,A,t,m,p,hp,hm,?_,ho⟩⟩
  apply (isSmoothHypersurface_iff_hasSmoothSupportAt t).mpr
  intro y
  by_cases h : HasSmoothSupportAt s (p y)
  · apply h.comap (ho y h).1
    have h' : ∀ᶠ z in 𝓝 y, HasSmoothSupportAt s (p z) :=
      hp.isBlowdownSequence.holomorphic.continuous.continuousAt.eventually
        ((isOpen_hasSmoothSupportAt s).mem_nhds h)
    exact h'.mono fun z hz ↦ (ho z hz).2.2
  · exact ht y (hv h)

theorem nonempty_curveResolution [CompactSpace X] (d : finrank ℂ E = 2)
    (hd : Dense {x | s.val x ≠ 0}) : Nonempty (CurveResolution s) := by
  obtain ⟨Y,_,_,_,_,κ,A,t,m,p,hp,hm,ht,hu⟩ := exists_resolution (s := s) d hd
  exact ⟨⟨d,hd,Y,κ,A,t,m,p,hp,hm,ht,hu⟩⟩

namespace CurveResolution

variable (R : CurveResolution s)

instance compactSpace [CompactSpace X] : CompactSpace R.Space := R.sequence.compact

theorem holomorphic : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ R.projection :=
  R.sequence.isBlowdownSequence.holomorphic

theorem proper : IsProperMap R.projection := R.sequence.isBlowdownSequence.proper

theorem strict_dense : Dense {y | R.strict.val y ≠ 0} := R.sequence.dense_nonzero R.dense

end CurveResolution

end ComplexGeometry
