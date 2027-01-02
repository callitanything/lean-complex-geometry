module

import ComplexGeometry.Surface.Anticanonical.SectionCoordinates
import ComplexGeometry.LineBundle.Section.Jacobian.ZeroLocus
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Section.Jacobian.Section
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
import ComplexGeometry.Surface.ProjectivePlane.TransversePencil

/-!
# The ramification divisor of a degree-one pencil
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
variable {a : M} {u : (H.power 2).sections}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M]
  [T2Space M] [ConnectedSpace M] in
theorem ne_smul_swap (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s) : ∀ c : ℂ, s ≠ c • t := by
  intro c hc
  have he : c ≠ 0 := fun h ↦ hs (by rw [hc,h,zero_smul])
  exact hn c⁻¹ (by rw [hc,inv_smul_smul₀ he])

theorem weightedJacobian_ne_at_center (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s)
    (ha : commonZeros s t = {a}) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) :
    (weightedJacobian k s t u).val a ≠ 0 := by
  obtain ⟨x,hx,hi⟩ := exists_unique_transverse_of_degree_one hu hp hs hn
  have he := singleton_eq_singleton_iff.mp (hx.symm.trans ha)
  subst x
  have hz : a ∈ commonZeros s t := ha.symm ▸ mem_singleton _
  exact weightedJacobian_ne_of_transverse (n := 2) k (by decide) hz.1 hz.2 hv hi

/-- The zero divisor is smooth even over a singular member of the pencil. -/
theorem isDefiningSection_weightedJacobian (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s)
    (ha : commonZeros s t = {a}) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) :
    IsDefiningSection (weightedJacobian k s t u) {x | (weightedJacobian k s t u).val x = 0} := by
  refine ⟨fun _ ↦ Iff.rfl,fun x hx ↦ ?_⟩
  have he : a ∈ commonZeros s t := ha.symm ▸ mem_singleton _
  by_cases h₁ : s.val x ≠ 0
  · exact (weightedJacobian_parameters hu hp he hn hv k h₁ hx).1
  have h₂ : t.val x ≠ 0 := by
    intro h
    have hx' : x ∈ commonZeros s t := ⟨not_not.mp h₁,h⟩
    rw [ha,mem_singleton_iff] at hx'
    subst x
    exact weightedJacobian_ne_at_center hu hp hs hn ha hv k hx
  have hz : (weightedJacobian k t s u).val x = 0 := by
    rw [weightedJacobian_swap]
    exact (congrArg Neg.neg hx).trans neg_zero
  have hj := (weightedJacobian_parameters hu hp (a := a) ⟨he.2,he.1⟩
    (ne_smul_swap hs hn) hv k h₂ hz).1
  rw [weightedJacobian_swap,sectionDifferential_neg] at hj
  intro z
  obtain ⟨v,hv⟩ := hj (-z)
  exact ⟨v,neg_injective hv⟩

end ComplexGeometry.LineCocycle
