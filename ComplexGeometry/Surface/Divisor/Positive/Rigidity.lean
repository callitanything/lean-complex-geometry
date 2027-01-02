module

import ComplexGeometry.Surface.Divisor.Positive.Restriction
import ComplexGeometry.Surface.Divisor.Positive.Powers
public import ComplexGeometry.Manifold.Germ.ScalarGerm
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Divisor.Connected.NumericallyConnectedUnit
import ComplexGeometry.Surface.Intersection.Local.RepeatedIntersection
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Vanishing of compatible ambient germs along a positive divisor
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

open LineCocycle
variable {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] {ι κ : Type*}
  {d : finrank ℂ E = 2} {K : LineCocycle E X κ} {L : LineCocycle E X ι}

open TopologicalSpace holomorphicGerms
variable {s : L.sections}

/-- Vanishing on the support and compatibility as ambient germs force
vanishing as germs along a nef divisor of positive square. -/
theorem zero_germ_of_positive (ha : algebraicDimension E X = 2) (h : L.IsNefOnCurves d)
    (hp : 0 < L.intersectionNumber d L) (hs : s ≠ 0)
    (F : ∀ y : X, holomorphicGerms E y)
    (hF : ∀ x, s.val x = 0 → ∃ (U : Opens X) (_ : x ∈ U) (u : HolomorphicFunction E U),
      ∀ y (hy : y ∈ U), s.val y = 0 → ofOpen E hy u = F y)
    {x : X} (hx : s.val x = 0) (h₀ : value (F x) = 0) : F x = 0 := by
  by_contra hn
  have hnunit : ¬ IsUnit (sectionGerm s x) := by
    rw [holomorphicGerms.isUnit_iff, value_sectionGerm,hx]
    simp
  obtain ⟨n,hnd⟩ := FiniteMultiplicity.of_not_isUnit hnunit hn
  let D := IsCompactDivisor.of_dense (dense_nonzero hs)
  let t := L.powSection s (n+1)
  have ht (y : X) : t.val y = 0 ↔ s.val y = 0 := by simp [t]
  have hc := connected_power_of_positive ha h hp D ⟨x,hx⟩ (Nat.succ_pos n)
  obtain ⟨w,hw⟩ := restrict_ambient_germs (s := t) F (by simp_rw [ht]; exact hF)
  obtain ⟨c,hc',_⟩ := hc.existsUnique_constant (D.powSection (n+1)) d w
  have he := hw x
  rw [← hc',map_smul,cohomologyZeroGerm_divisorOne,← map_smul] at he
  have hd : sectionGerm t x ∣ c • (1 : holomorphicGerms E x) - F x := by
    rw [← divisorGerm_eq_zero_iff t (trivial E X),map_sub,he,sub_self]
  have hc0 : c = 0 := by
    obtain ⟨z,hz⟩ := hd
    have hh := congrArg holomorphicGerms.value hz
    simpa [map_sub,map_smul,h₀,value_sectionGerm,(ht x).mpr hx] using hh
  rw [hc0,zero_smul,zero_sub,dvd_neg,show t = L.powSection s (n+1) from rfl,sectionGerm_powSection] at hd
  exact hnd hd

end ComplexGeometry.SurfaceIndex
