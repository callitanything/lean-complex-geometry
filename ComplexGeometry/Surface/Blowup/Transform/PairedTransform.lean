module

import ComplexGeometry.Surface.Blowup.Transform.PartialTransform
public import ComplexGeometry.Surface.Exceptional.ExceptionalMultiplicity
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.LineBundle.Section.FiniteMultiplicity
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Blowup.Transform.StrictIntersection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Canceling the smaller exceptional multiplicity of a pair of sections
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [ConnectedSpace X]
  (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  {ι κ : Type} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections}

theorem exists_paired_transform_of_le
    (hs : Dense {x | s.val x ≠ 0}) (ht : Dense {x | t.val x ≠ 0})
    (hf : (commonZeros s t).Finite)
    (hm : (L.multiplicityAt s a).toNat ≤ (K.multiplicityAt t a).toNat) :
    let m := (L.multiplicityAt s a).toNat
    ∃ u : (transformLine e a L m).sections, ∃ v : (transformLine e a K m).sections,
      Dense {x | u.val x ≠ 0} ∧ Dense {x | v.val x ≠ 0} ∧ (commonZeros u v).Finite := by
  have hv := multiplicityAt_ne_top_of_dense hs a
  obtain ⟨v,hv',he⟩ := exists_partial_transform e a ht hm
  refine ⟨strictTransform e a s hv,v,
    dense_nonzero (strictTransform_ne_zero e a s hv),hv',?_⟩
  apply (finite_commonZeros_strict_total e a hv hf).subset
  exact fun x hx ↦ ⟨hx.1,he x hx.2⟩

/-- There is a common positive exceptional multiplicity for which the two
lines have sections with finite common zero set. The proof constructs
one of the sections as a strict transform. -/
theorem exists_paired_transform
    (hs : Dense {x | s.val x ≠ 0}) (ht : Dense {x | t.val x ≠ 0})
    (hf : (commonZeros s t).Finite) (ha : a ∈ commonZeros s t) :
    ∃ m : ℕ, 0 < m ∧ ∃ u : (transformLine e a L m).sections, ∃ v : (transformLine e a K m).sections,
      Dense {x | u.val x ≠ 0} ∧ Dense {x | v.val x ≠ 0} ∧ (commonZeros u v).Finite := by
  have hpos {κ' : Type} {A : LineCocycle E X κ'} {w : A.sections}
      (hw : Dense {x | w.val x ≠ 0}) (hz : w.val a = 0) :
      0 < (A.multiplicityAt w a).toNat :=
    ENat.toNat_pos ((multiplicityAt_pos w a).mpr hz).ne' (multiplicityAt_ne_top_of_dense hw a)
  rcases le_total (L.multiplicityAt s a).toNat (K.multiplicityAt t a).toNat with h | h
  · exact ⟨_,hpos hs ha.1,exists_paired_transform_of_le e a hs ht hf h⟩
  have hf' : (commonZeros t s).Finite := hf.subset fun _ hx ↦ ⟨hx.2,hx.1⟩
  obtain ⟨v,u,hv,hu,he⟩ := exists_paired_transform_of_le e a ht hs hf' h
  exact ⟨_,hpos ht ha.2,u,v,hu,hv,he.subset fun _ hx ↦ ⟨hx.2,hx.1⟩⟩

end ComplexGeometry.PointBlowup
