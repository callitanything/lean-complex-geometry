module

public import ComplexGeometry.Topology.Covering.Lift.LiftPathHomotopy
import ComplexGeometry.Topology.Covering.Lift.LiftComposition
import ComplexGeometry.Topology.Homotopy.HomotopicMaps
public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap
import ComplexGeometry.Topology.FiberBundle.Transport.LiftComparison

/-!
# Transport of rational homology factors through the fundamental groupoid
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {p : C(X, B)} {a b c : B} {γ : Path a b}

namespace HasLocalProducts

/-- Transport of rational homology along a path. -/
def pathAction (h : HasLocalProducts p) (γ : Path a b) (n : ℕ) :
    RationalHomology ↥(p ⁻¹' {a}) n →ₗ[ℚ] RationalHomology ↥(p ⁻¹' {b}) n :=
  RationalHomology.map (h.nonempty_fiberPathLift γ).some.last n

variable [T2Space X] [CompactSpace ↥(p ⁻¹' {a})] (h : HasLocalProducts p)

theorem pathAction_eq (T : FiberPathLift p γ) (n : ℕ) :
    h.pathAction γ n = RationalHomology.map T.last n := by
  exact RationalHomology.map_eq_of_homotopic
    ((h.nonempty_fiberPathLift γ).some.last_homotopic T) n

theorem pathAction_congr {δ : Path a b} (hγ : γ.Homotopic δ) (n : ℕ) :
    h.pathAction γ n = h.pathAction δ n := by
  let T := (h.nonempty_fiberPathLift γ).some
  obtain ⟨S, hS⟩ := h.exists_fiberPathLift_of_homotopic hγ T
  rw [h.pathAction_eq T n, h.pathAction_eq S n, hS]

theorem pathAction_refl (n : ℕ) :
    h.pathAction (Path.refl a) n = LinearMap.id := by
  let T := (h.nonempty_fiberPathLift (Path.refl a)).some
  rw [h.pathAction_eq T n]
  exact (RationalHomology.map_eq_of_homotopic T.last_refl n).trans
    (RationalHomology.map_id _ n)

theorem pathAction_trans (γ : Path a b) (δ : Path b c) (n : ℕ) :
    h.pathAction (γ.trans δ) n = (h.pathAction δ n).comp (h.pathAction γ n) := by
  let T := (h.nonempty_fiberPathLift γ).some
  let S := (h.nonempty_fiberPathLift δ).some
  let R := (h.nonempty_fiberPathLift (γ.trans δ)).some
  rw [h.pathAction_eq R n, h.pathAction_eq T n]
  change RationalHomology.map R.last n =
    (RationalHomology.map S.last n).comp (RationalHomology.map T.last n)
  rw [RationalHomology.map_comp]
  exact RationalHomology.map_eq_of_homotopic (T.last_trans S R) n

end HasLocalProducts

end ComplexGeometry
