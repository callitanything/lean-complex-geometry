module

import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
import ComplexGeometry.Divisor.Reduced.ReducedPowerIso
import ComplexGeometry.Divisor.Reduced.ReducedUnit
import ComplexGeometry.Surface.Normalization.Intersection
import ComplexGeometry.LineBundle.Section.Identity
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection

/-!
# An irreducible divisor pairing to one is reduced
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type} {H : LineCocycle E M ι} {s : H.sections}
variable {κ : Type*} {K : LineCocycle E M κ} {S : Set M}

omit [CompactSpace M] [ConnectedSpace M] [FiniteDimensional ℂ E] [T2Space M]
    [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem IsReducedSection.powSection_one (hr : H.IsReducedSection s S) :
    (H.power (1 : ℕ)).IsReducedSection (H.powSection s 1) S := by
  intro i x hx
  have he : (H.power (1 : ℕ)).coeff (H.powSection s 1).val i = H.coeff s.val i := by
    funext y
    simp [coeff,power]
  rw [he]
  exact hr i x hx

theorem isReducedSection_of_irreducible_of_intersection_one (hs : s ≠ 0)
    (hi : IsIrreducibleAnalyticSubset E {x | s.val x = 0})
    (hd : H.intersectionNumber d K = 1) :
    H.IsReducedSection s {x | s.val x = 0} := by
  have h : IsAnalyticHypersurface E {x | s.val x = 0} :=
    isAnalyticHypersurface_of_dense_nonzero (s := s) (H.dense_nonzero hs)
  have hr := h.isReduced_reducedSection
  obtain ⟨n,f,hf⟩ := hr.exists_powerIso h hi (u := s) hs (fun _ hx ↦ hx)
  have hn : (n : ℤ) * h.reducedLine.intersectionNumber d K = 1 := by
    rw [← f.intersectionNumber_left,intersectionNumber_power_left] at hd
    exact hd
  have h1 : n = 1 := Nat.dvd_one.mp (by
    have hh : (n : ℤ) ∣ 1 := ⟨_,hn.symm⟩
    exact_mod_cast hh)
  subst n
  exact hr.powSection_one.of_mapSections hf f.ne_zero

end ComplexGeometry.LineCocycle
