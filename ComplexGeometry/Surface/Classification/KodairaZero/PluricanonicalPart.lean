module

import ComplexGeometry.Surface.Divisor.Component.OrthogonalSupport
import ComplexGeometry.Surface.Elliptic.Adjunction.AdjointEuler
import ComplexGeometry.Surface.Adjunction.ArithmeticAdjunction
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
public import ComplexGeometry.Surface.Exceptional.Basic
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Divisor.Component.IsotropicPart
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.MinimalModel.CanonicalDegrees
import ComplexGeometry.Manifold.Canonical.Ring.GrowthMultiples

/-!
# A genus-one part of a pluricanonical divisor in Kodaira dimension zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (hm : IsMinimalSurface E X) (hk : kodairaDimension E X = 0)
  {m : ℕ} {u : ((canonicalLine E X).power m).sections} (hu : u ≠ 0)

include hm hk hu

/-- The part is numerically connected, with the full multiplicities.
The adjoint has degree zero on each reduced component. -/
theorem IsMinimalSurface.exists_genus_one_part_of_kodairaDimension_zero
    (hz : ∃ x, u.val x = 0) :
    ∃ (ι : Type) (F : LineCocycle E X ι) (s : F.sections) (D : IsCompactDivisor s),
      DividesSection s u ∧ D.IsNumericallyConnected hm.dimension ∧
      F.intersectionNumber hm.dimension F = 0 ∧
      (canonicalLine E X).intersectionNumber hm.dimension F = 0 ∧
      arithmeticGenus s = 1 ∧
      (∀ i, (D.componentDivisor i).degree hm.dimension ((canonicalLine E X).tensor F) = 0) ∧
      finrank ℂ (moduleCohomology (divisorStructureModule s) 1) = 1 := by
  let K := canonicalLine E X
  let d := hm.dimension
  have hn : kodairaDimension E X ≠ ⊥ := by simp [hk]
  have h := hm.canonical_isNefOnCurves hn
  have hkk : K.intersectionNumber d K = 0 :=
    hm.canonicalSquare_eq_zero_of_kodairaDimension_lt_two hn (by simp [hk])
  have hku : K.intersectionNumber d (K.power m) = 0 := by
    rw [intersectionNumber_power_right,hkk,mul_zero]
  let B := IsCompactDivisor.of_dense (dense_nonzero hu)
  have h₀ := B.component_degree_zero_of_nef (h.power m)
    (by rw [intersectionNumber_power_left,hku,mul_zero])
  obtain ⟨ι,F,s,D,hd,hc,hF⟩ := B.exists_numericallyConnected_isotropic_part d h₀ hz
  have hsub : {x | s.val x = 0} ⊆ {x | u.val x = 0} :=
    fun _ hx ↦ zero_of_dividesSection hd hx
  have ho := B.orthogonal_of_supported_of_nef h hku hsub
  have ha : arithmeticGenus s = 1 := by
    have he := arithmeticGenus_adjunction d D.dense
    rw [ho,hF] at he
    omega
  refine ⟨ι,F,s,D,hd,hc,hF,ho,ha,?_,?_⟩
  · intro i
    have hK := D.component_degree_zero_of_nef h ho i
    have hJ := B.component_degree_zero_of_supported_of_square_zero h₀ hsub hF D i
    rw [IsCompactDivisor.degree_eq_intersectionNumber] at hK hJ ⊢
    rw [intersectionNumber_tensor_left,hK,hJ,add_zero]
  exact_mod_cast (D.finrank_structure_one d hc).trans ha

end ComplexGeometry
