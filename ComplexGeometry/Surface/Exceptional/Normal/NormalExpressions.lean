module

public import ComplexGeometry.Surface.Exceptional.Normal.NormalModel
public import ComplexGeometry.Analysis.Gluing.Normal.InverseCoefficients
public import ComplexGeometry.Surface.Exceptional.Coordinates.NormalDiscs

/-!
# Local expressions in the two charts of the blow-up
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

def correction (S : T.Arcs) (p : ↥T.centers) (y : PointBlowup e (0 : E)) : E :=
  y.direction.elim (S.sol.inverseValue p 0 (e y.base).2)
    (fun z ↦ S.sol.value p z (e y.base).1)

def expression (S : T.Arcs) (p : ↥T.centers) (y : PointBlowup e (0 : E)) : E :=
  S.correction e p y + T.center p y.direction

theorem correction_finite (S : T.Arcs) (p : ↥T.centers) (hy : y.direction = ↑z) :
    S.correction e p y = S.sol.value p z (e y.base).1 := by
  simp [correction,hy]

theorem correction_affine (S : T.Arcs) (p : ↥T.centers) (hy : y.direction ∈ affine.source) :
    S.correction e p y = S.sol.value p (affine y.direction) (e y.base).1 :=
  S.correction_finite e p (affine.left_inv hy).symm

theorem correction_inverse (S : T.Arcs) (p : ↥T.centers)
    (hy : y.direction ∈ atInfinity.source) :
    S.correction e p y = S.sol.inverseValue p (atInfinity y.direction) (e y.base).2 := by
  have he := axis_transfer e hy
  unfold correction
  generalize y.direction = x at hy he ⊢
  induction x using OnePoint.rec with
  | infty => simp
  | coe w =>
    have hw : w ≠ 0 := by simpa using hy
    rw [he,atInfinity_coe,S.sol.inverseValue_ne p (inv_ne_zero hw)]
    simp

theorem expression_finite (S : T.Arcs) (p : ↥T.centers) (hy : y.direction = ↑z) :
    S.expression e p y = S.output p z (e y.base).1 := by
  rw [expression,S.correction_finite e p hy,hy]
  rfl

@[simp] theorem correction_exceptional (S : T.Arcs) (p : ↥T.centers) (x : RiemannSphere) :
    S.correction e p (exceptional e (0 : E) x) = 0 := by
  change x.elim (S.sol.inverseValue p 0 (e (0 : E)).2)
    (fun z ↦ S.sol.value p z (e (0 : E)).1) = 0
  induction x using OnePoint.rec <;> simp

@[simp] theorem expression_exceptional (S : T.Arcs) (p : ↥T.centers) (x : RiemannSphere) :
    S.expression e p (exceptional e (0 : E) x) = T.center p x := by
  rw [expression,S.correction_exceptional,zero_add]
  rfl

omit [FiniteDimensional ℂ E] in
theorem small_finite (hy : y.direction = ↑z) (hu : y ∈ tube e ρ) :
    ‖(e y.base).1‖ * weight z < ρ := by
  have he := plane_norm e (c := false) (y := y) (by rw [hy]; simp [affine])
  simp only [hy,angle_false,affine_coe] at he
  exact he.trans_lt hu

omit [FiniteDimensional ℂ E] in
theorem small_inverse (hy : y.direction ∈ atInfinity.source) (hu : y ∈ tube e ρ) :
    ‖(e y.base).2‖ * weight (atInfinity y.direction) < ρ :=
  (plane_norm e (c := true) hy).trans_lt hu

end Atlas.Arcs

end ExceptionalNeighborhood

end ComplexGeometry
