module

import ComplexGeometry.Surface.Anticanonical.Quartic
import ComplexGeometry.Surface.Anticanonical.RegularMember
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Section.Differential.Bracket
public import ComplexGeometry.LineBundle.Section.Jacobian.Section
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
import ComplexGeometry.Divisor.DefiningSection.Transport
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.LineBundle.Section.Jacobian.CriticalBracket
import ComplexGeometry.Surface.Anticanonical.TransverseSection
import ComplexGeometry.Surface.Divisor.Component.ComponentProperness

/-!
# A finite intersection supported at the critical points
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
variable (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s)
    (ha : commonZeros s t = {a}) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) (e : (H.weightedJacobianLine 2).Iso (H.power 3))
    (he : v = e.sectionsEquiv (weightedJacobian k s t u))

include hu hp hs hn ha hv he

theorem commonZeros_cubic_quartic :
    commonZeros v (weightedJacobian k s t v) = {x | x ≠ a ∧ sectionBracket s t x = 0} := by
  ext y
  constructor
  · intro hy
    refine ⟨?_,bracket_zero_of_cubic_quartic hu hp hs hn ha hv k e he hy⟩
    intro hh
    subst y
    have hz := hy.1
    rw [he,e.sectionsEquiv_zero_iff] at hz
    exact weightedJacobian_ne_at_center hu hp hs hn ha hv k hz
  · rintro ⟨hy,hb⟩
    have h : s.val y ≠ 0 ∨ t.val y ≠ 0 := by
      by_contra! hn'
      exact hy (show y ∈ ({a} : Set M) from ha ▸ (show y ∈ commonZeros s t from hn'))
    refine ⟨?_,weightedJacobian_zero_of_bracket s t k v h hb⟩
    rw [he,e.sectionsEquiv_zero_iff]
    exact weightedJacobian_zero_of_bracket s t k u h hb

theorem finite_commonZeros_cubic_quartic :
    (commonZeros v (weightedJacobian k s t v)).Finite := by
  have h₀ : v.val a ≠ 0 := by
    rw [he,Ne,e.sectionsEquiv_zero_iff]
    exact weightedJacobian_ne_at_center hu hp hs hn ha hv k
  have hn' : v ≠ 0 := fun h ↦ h₀ (h ▸ rfl)
  let D := IsCompactDivisor.of_dense ((H.power 3).dense_nonzero hn')
  apply (D.finite_commonZeros_iff d).mpr
  intro C
  obtain ⟨y,hy,hy',hr⟩ := exists_regular_ratio_on_component hp ha h₀ D C
  refine ⟨y,hy,fun h ↦ ?_⟩
  have hb := bracket_zero_of_cubic_quartic hu hp hs hn ha hv k e he
    (x := y) ⟨IsCompactDivisor.component_zero C hy,h⟩
  obtain ⟨w,hw⟩ := hr 1
  rw [(sectionBracket_zero_iff s t hy').mp hb] at hw
  exact zero_ne_one hw

end ComplexGeometry.LineCocycle
