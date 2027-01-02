module

import ComplexGeometry.Surface.Divisor.Component.PositiveDegreeOne
import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection
import ComplexGeometry.Surface.Intersection.Local.TransverseLength
import ComplexGeometry.LineBundle.Section.Compact
import ComplexGeometry.Divisor.Reduced.ReducedDivision
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Transverse intersections of two independent sections of degree one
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
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}

omit [FiniteDimensional ℂ E] [T2Space M] in
theorem DividesSection.exists_smul_of_compact (hd : DividesSection s t) :
    ∃ c : ℂ, t = c • s := by
  obtain ⟨a,rfl⟩ := hd
  obtain ⟨c,rfl⟩ := proportional_to_frame a (Hom.identity H) (fun _ ↦ one_ne_zero)
  refine ⟨c,Subtype.ext (funext fun x ↦ ?_)⟩
  change c * (1 : ℂ) * s.val x = c * s.val x
  rw [mul_one]

theorem finite_commonZeros_of_irreducible (d : finrank ℂ E = 2)
    (hr : H.IsReducedSection s {x | s.val x = 0})
    (hi : IsIrreducibleAnalyticSubset E {x | s.val x = 0})
    (ht : ∀ c : ℂ, t ≠ c • s) :
    (commonZeros s t).Finite := by
  apply ((IsCompactDivisor.of_dense hr.dense_nonzero).finite_commonZeros_iff d).mpr
  intro C
  have he : C.val = {x | s.val x = 0} :=
    Subset.antisymm C.property.1.2 (C.property.2 ⟨hi,Subset.rfl⟩ C.property.1.2)
  rw [he]
  by_contra! hn
  have hd : DividesSection s t := hr.dividesSection_iff.mpr hn
  obtain ⟨c,hc⟩ := hd.exists_smul_of_compact
  exact ht c hc

theorem exists_unique_transverse_of_degree_one
    (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (hs : s ≠ 0) (ht : ∀ c : ℂ, t ≠ c • s) :
    ∃ x, commonZeros s t = {x} ∧
      Injective ((sectionDifferential s x).prod (sectionDifferential t x)) := by
  classical
  have hd := H.dense_nonzero hs
  obtain ⟨hr,hi⟩ := reduced_irreducible_of_degree_one hp hd hu
  have hf := finite_commonZeros_of_irreducible d hr hi ht
  have hb := ncard_commonZeros_le_intersectionNumber d hd hf
  have hn := (intersectionNumber_pos_iff d hd hf).mp (by omega)
  have hpos := (Set.ncard_pos hf).mpr hn
  obtain ⟨x,hx⟩ := Set.ncard_eq_one.mp (show (commonZeros s t).ncard = 1 by omega)
  have hx' : x ∈ commonZeros s t := hx.symm ▸ mem_singleton _
  refine ⟨x,hx,?_⟩
  let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,d])
  apply (localIntersection_eq_one_iff e hx'.1 hx'.2).mp
  have he : hf.toFinset = {x} := by ext y; simp [hx]
  rw [intersectionNumber_eq_sum_commonZeros d hd hf,he,Finset.sum_singleton] at hu
  exact_mod_cast hu

end ComplexGeometry.LineCocycle
