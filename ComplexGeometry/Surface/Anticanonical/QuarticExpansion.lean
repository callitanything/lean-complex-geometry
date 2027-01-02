module

import ComplexGeometry.Surface.Anticanonical.CriticalParameters
import ComplexGeometry.Surface.Intersection.Local.SliceExpansion
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Section.Differential.Bracket
public import ComplexGeometry.LineBundle.Section.Jacobian.Section
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
import ComplexGeometry.Divisor.DefiningSection.Transport
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.LineBundle.Section.Jacobian.CriticalBracket
import ComplexGeometry.Surface.Anticanonical.CriticalSet
import ComplexGeometry.Surface.Anticanonical.TransverseSection

/-!
# Expansion of the quartic in the square and cubic ratios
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
    (k : Basis (Fin 2) ℂ E) (i : (H.weightedJacobianLine 2).Iso (H.power 3))
    (he : v = i.sectionsEquiv (weightedJacobian k s t u))

variable (hx : s.val x ≠ 0) (hz : sectionBracket s t x = 0)
variable (e : E ≃L[ℂ] ℂ × ℂ)

include hu hp hs hn ha hv he hx hz e in
theorem exists_quartic_expansion :
    ∃ (g : ℂ → ℂ) (A : M → ℂ), AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧
      analyticOrderAt g 0 = (localIntersection v (weightedJacobian k s t v) x : ℕ∞) ∧
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ A x ∧
      ∀ᶠ y in 𝓝 x, (H.weightedJacobianLine 3).coeff (weightedJacobian k s t v).val
        ((H.weightedJacobianLine 3).indexAt x) y =
        g (u.val y / s.val y ^ 2 - u.val x / s.val x ^ 2) + A y * (v.val y / s.val y ^ 3) := by
  have hh : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ u.val y / s.val y ^ 2) x :=
    (H.power 2).contMDiffAt_div u (H.powSection s 2) (pow_ne_zero 2 hx)
  have hw : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ v.val y / s.val y ^ 3) x :=
    (H.power 3).contMDiffAt_div v (H.powSection s 3) (pow_ne_zero 3 hx)
  have hR := weightedJacobian_zero_of_bracket s t k u (Or.inl hx) hz
  have hv₀ : v.val x = 0 := by rw [he,i.sectionsEquiv_zero_iff]; exact hR
  have hd : IsDefiningSection v {y | (weightedJacobian k s t u).val y = 0} := by
    rw [he]
    exact (isDefiningSection_weightedJacobian hu hp hs hn ha hv k).map_iso i
  refine exists_slice_expansion e (hh.sub (contMDiffAt_const
      (c := u.val x / s.val x ^ 2))) (sub_self _) hw (by rw [hv₀,zero_div])
    (injective_square_cubic_critical hu hp hn ha hv k i he hx hz) ?_ hd
    (weightedJacobian_zero_of_bracket s t k v (Or.inl hx) hz)
    (isolatedCommonZeroAt_of_finite x (finite_commonZeros_cubic_quartic hu hp hs hn ha hv k i he))
  filter_upwards [(isOpen_nonzero s).mem_nhds hx] with y hy
  exact div_eq_zero_iff.trans (or_iff_left (pow_ne_zero 3 hy))

end ComplexGeometry.LineCocycle
