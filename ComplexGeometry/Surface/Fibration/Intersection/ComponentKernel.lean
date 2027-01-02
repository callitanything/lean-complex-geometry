module

public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
public import ComplexGeometry.Surface.Fibration.Intersection.ComponentMatrix
import ComplexGeometry.Algebra.IntersectionMatrix.IntegralIntersection
import ComplexGeometry.Algebra.IntersectionMatrix.IntersectionDiagonal
import ComplexGeometry.Algebra.IntersectionMatrix.PrimitiveIntersections
import ComplexGeometry.Surface.Divisor.Connected.SupportConnected
import ComplexGeometry.Surface.Divisor.Connected.WeightedConnectedness

/-!
# Zariski's lemma for a connected divisor perpendicular to each of its components
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle Matrix

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}

namespace LineCocycle

namespace IsCompactDivisor

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (D : IsCompactDivisor s) (C : ↥(divisorComponents s))
  [T2Space X] (d : finrank ℂ E = 2)
  [Fintype ↥(divisorComponents s)] (hc : IsConnected {x | s.val x = 0})
  (h₀ : ∀ i, (D.componentDivisor i).degree d L = 0)

include h₀

theorem componentMatrix_mul_weight :
    D.componentMatrix d *ᵥ (fun i ↦ (D.weight i : ℤ)) = 0 :=
  (D.componentMatrix_mulVec d (Subset.refl _)).trans (funext h₀)

theorem componentMatrix_nonpos (x : ↥(divisorComponents s) → ℤ) :
    x ⬝ᵥ D.componentMatrix d *ᵥ x ≤ 0 :=
  IntersectionMatrix.int_nonpos (D.componentMatrix_isSymm d) D.weight_pos (D.componentMatrix_mul_weight d h₀)
    (D.componentMatrix_nonneg d) x

theorem componentMatrix_diagonal_nonpos : D.componentMatrix d C C ≤ 0 :=
  IntersectionMatrix.diagonal_nonpos (D.componentMatrix_isSymm d) D.weight_pos (D.componentMatrix_mul_weight d h₀)
    (D.componentMatrix_nonneg d) C

theorem isZeroConnected (hx : ∃ x, s.val x = 0) : D.IsMConnected d 0 := by
  apply (D.isMConnected_iff_weighted d 0).mpr
  refine ⟨hx,?_⟩
  intro u v he _ _
  rw [D.degree_weighted_pair]
  exact IntersectionMatrix.split_nonneg (D.componentMatrix_isSymm d) D.weight_pos (D.componentMatrix_mul_weight d h₀)
    (D.componentMatrix_nonneg d) he

include hc

theorem componentMatrix_diagonal_neg [Nontrivial ↥(divisorComponents s)] :
    D.componentMatrix d C C < 0 :=
  IntersectionMatrix.diagonal_neg (D.componentMatrix_isSymm d) D.weight_pos (D.componentMatrix_mul_weight d h₀)
    (D.componentMatrix_nonneg d) (D.connected_graph_iff.mpr hc) (D.componentMatrix_pos d) C

theorem componentMatrix_eq_zero_iff {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (x : ↥(divisorComponents s) → R) :
    x ⬝ᵥ (D.componentMatrix d).map (Int.cast : ℤ → R) *ᵥ x = 0 ↔
      ∃ r : R, ∀ i, x i = r * (D.weight i : R) :=
  IntersectionMatrix.cast_eq_zero_iff (D.componentMatrix_isSymm d) D.weight_pos (D.componentMatrix_mul_weight d h₀)
    (D.componentMatrix_nonneg d) (D.connected_graph_iff.mpr hc) (D.componentMatrix_pos d) R x

theorem componentMatrix_int_eq_zero_iff (x : ↥(divisorComponents s) → ℤ) :
    x ⬝ᵥ D.componentMatrix d *ᵥ x = 0 ↔
      ∃ k : ℤ, ∀ i, x i = k * (D.primitiveWeight i : ℤ) :=
  IntersectionMatrix.int_eq_zero_iff (D.componentMatrix_isSymm d) D.weight_pos (D.componentMatrix_mul_weight d h₀)
    (D.componentMatrix_nonneg d) (D.connected_graph_iff.mpr hc) (D.componentMatrix_pos d) x

theorem componentMatrix_kernel (x : ↥(divisorComponents s) → ℤ) :
    D.componentMatrix d *ᵥ x = 0 ↔
      ∃ k : ℤ, ∀ i, x i = k * (D.primitiveWeight i : ℤ) :=
  IntersectionMatrix.int_mulVec_eq_zero_iff (D.componentMatrix_isSymm d) D.weight_pos (D.componentMatrix_mul_weight d h₀)
    (D.componentMatrix_nonneg d) (D.connected_graph_iff.mpr hc) (D.componentMatrix_pos d) x

theorem weightOn_eq_gcd_mul (h : {x | a.val x = 0} ⊆ {x | s.val x = 0})
    (hk : ∀ i, (D.componentDivisor i).degree d K = 0) :
    ∀ i, D.weightOn i a = (Finset.univ.gcd fun j ↦ D.weightOn j a) * D.primitiveWeight i :=
  (IntersectionMatrix.nat_mulVec_eq_zero_iff (D.componentMatrix_isSymm d) D.weight_pos (D.componentMatrix_mul_weight d h₀)
    (D.componentMatrix_nonneg d) (D.connected_graph_iff.mpr hc) (D.componentMatrix_pos d) _).mp
    ((D.componentMatrix_mulVec d h).trans (funext hk))

theorem exists_iso_primitive_pow_of_degree_zero
    (h : {x | a.val x = 0} ⊆ {x | s.val x = 0})
    (hk : ∀ i, (D.componentDivisor i).degree d K = 0) :
    ∃ e : K.Iso (D.primitiveLine.power (↑(Finset.univ.gcd fun j ↦ D.weightOn j a) : ℤ)),
      e.sectionsEquiv a =
        D.primitiveLine.powSection D.primitiveSection (Finset.univ.gcd fun j ↦ D.weightOn j a) :=
  D.exists_iso_primitive_pow_of_weights h _ (D.weightOn_eq_gcd_mul d hc h₀ h hk)

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
