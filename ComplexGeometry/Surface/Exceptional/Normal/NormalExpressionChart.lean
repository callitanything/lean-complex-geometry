module

public import ComplexGeometry.Surface.Exceptional.Normal.NormalExpressions
import ComplexGeometry.Analysis.Gluing.Arc.InverseArc
import ComplexGeometry.Surface.Exceptional.Coordinates.NormalInfinity

/-!
# The local expressions stay in the charts and agree as points of the surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

namespace ExceptionalNeighborhood

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {i : RiemannSphere → X} {a x : RiemannSphere} {z : ℂ}
variable [FiniteDimensional ℂ E] {P : NormalProjection E i (hyperplane.power (-1))}

open ProjectiveGrowth

namespace Atlas.Arcs

variable {T : Atlas P} {p q r : ↥T.centers} {S : T.Arcs} {ρ : ℝ} {t : ℂ}

open PointBlowup

variable (e : E ≃L[ℂ] ℂ × ℂ) {y : PointBlowup e (0 : E)}

variable [CompleteSpace E]

namespace Radius

variable (h : S.Radius ρ)

include h

theorem expression_mem (hy : y ∈ tube e ρ) (hp : y.direction ∈ T.patch p) :
    S.expression e p y ∈ (T.chart p).target := by
  obtain ⟨x,hx⟩ := show ∃ x, y.direction = x from ⟨_,rfl⟩
  induction x using OnePoint.rec with
  | coe z =>
    rw [S.expression_finite e p hx]
    rw [hx] at hp
    exact (h.valid (p := p) (q := p) hp hp (small_finite e hx hy)).1
  | infty =>
    have hm : y.direction ∈ atInfinity.source := by simp [hx]
    have hc : atInfinity y.direction ∈ T.inversePatch p := by
      change atInfinity.symm (atInfinity y.direction) ∈ T.patch p
      rwa [atInfinity.left_inv hm]
    have hs := scaled S (small_inverse e hm hy)
    have hn := S.sol.norm_inverseValue (T.open_inversePatch p) T.affine_of_inverse hc
      (hs.le.trans h.small)
    rw [expression,S.correction_inverse e p hm]
    exact (h.overlap (hn.trans_lt (mul_lt_mul_of_pos_left hs (by norm_num))) hp hp).1

theorem agree (hy : y ∈ tube e ρ) (hp : y.direction ∈ T.patch p) (hq : y.direction ∈ T.patch q) :
    (T.chart p).symm (S.expression e p y) = (T.chart q).symm (S.expression e q y) := by
  obtain ⟨x,hx⟩ := show ∃ x, y.direction = x from ⟨_,rfl⟩
  rw [hx] at hp hq
  induction x using OnePoint.rec with
  | coe z =>
    rw [S.expression_finite e p hx,S.expression_finite e q hx]
    exact h.overlap_output (p := p) (q := q) hp hq (small_finite e hx hy)
  | infty =>
    have he : p = q := Subtype.ext ((T.center_infinity hp).trans (T.center_infinity hq).symm)
    rw [he]

end Radius

end Atlas.Arcs

end ExceptionalNeighborhood

end ComplexGeometry
