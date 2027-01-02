module

import ComplexGeometry.LineBundle.Section.Jacobian.ThirdZero
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Section.Differential.Bracket
public import ComplexGeometry.LineBundle.Section.Jacobian.Section
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
import ComplexGeometry.Divisor.DefiningSection.Transport
import ComplexGeometry.LineBundle.Section.Jacobian.CriticalBracket
import ComplexGeometry.LineBundle.Section.Jacobian.ZeroLocus
import ComplexGeometry.Surface.Anticanonical.SectionCoordinates
import ComplexGeometry.Surface.Anticanonical.TransverseSection

/-!
# The quartic equation on the ramification curve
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
variable {a : M} {u : (H.power 2).sections} {x : M}
variable {v : (H.power 3).sections}

theorem quartic_ne_of_regular_ratio (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (ha : a ∈ commonZeros s t) (hn : ∀ c : ℂ, t ≠ c • s) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) (hx : s.val x ≠ 0)
    (hz : (weightedJacobian k s t u).val x = 0) (hz' : v.val x = 0)
    {c : ℂ} (hc : c ≠ 0)
    (hd : sectionDifferential v x = c • sectionDifferential (weightedJacobian k s t u) x)
    (hr : modelDifferential E ℂ (fun y ↦ t.val y / s.val y) x ≠ 0) :
    (weightedJacobian k s t v).val x ≠ 0 :=
  weightedJacobian_ne_of_parameters k hz' hx hc hd
    ((weightedJacobian_parameters hu hp ha hn hv k hx hz).2.1 hr)

theorem bracket_zero_of_cubic_quartic (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s)
    (ha : commonZeros s t = {a}) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) (e : (H.weightedJacobianLine 2).Iso (H.power 3))
    (he : v = e.sectionsEquiv (weightedJacobian k s t u))
    (hz : x ∈ commonZeros v (weightedJacobian k s t v)) :
    sectionBracket s t x = 0 := by
  have h₀ := hz.1
  rw [he,e.sectionsEquiv_zero_iff] at h₀
  have hd : sectionDifferential v x =
      e.hom.val x • sectionDifferential (weightedJacobian k s t u) x := by
    rw [he,e.sectionDifferential_at_zero h₀]
  have hₐ : a ∈ commonZeros s t := ha.symm ▸ mem_singleton _
  by_cases h₁ : s.val x ≠ 0
  · apply (sectionBracket_zero_iff s t h₁).mpr
    exact not_not.mp fun hn' ↦ quartic_ne_of_regular_ratio hu hp hₐ hn hv k h₁ h₀ hz.1
      (e.ne_zero x) hd hn' hz.2
  have h₂ : t.val x ≠ 0 := by
    intro h
    have hx : x ∈ commonZeros s t := ⟨not_not.mp h₁,h⟩
    rw [ha,mem_singleton_iff] at hx
    exact weightedJacobian_ne_at_center hu hp hs hn ha hv k (hx ▸ h₀)
  have h₃ : (weightedJacobian k t s u).val x = 0 := by
    rw [weightedJacobian_swap]
    exact (congrArg Neg.neg h₀).trans neg_zero
  have h₄ : sectionDifferential v x =
      (-e.hom.val x) • sectionDifferential (weightedJacobian k t s u) x := by
    rw [weightedJacobian_swap,sectionDifferential_neg,neg_smul,smul_neg,neg_neg,hd]
  have h₅ : sectionBracket t s x = 0 := by
    apply (sectionBracket_zero_iff t s h₂).mpr
    apply not_not.mp
    intro hr
    apply quartic_ne_of_regular_ratio hu hp (a := a) ⟨hₐ.2,hₐ.1⟩
      (ne_smul_swap hs hn) hv k h₂ h₃ hz.1 (neg_ne_zero.mpr (e.ne_zero x)) h₄ hr
    rw [weightedJacobian_swap]
    exact (congrArg Neg.neg hz.2).trans neg_zero
  rw [sectionBracket_swap] at h₅
  exact neg_eq_zero.mp h₅

end ComplexGeometry.LineCocycle
