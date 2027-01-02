module

public import ComplexGeometry.Surface.Intersection.Curvature.Blowup
public import ComplexGeometry.Surface.Period.Pointwise.Integral
import ComplexGeometry.Surface.Intersection.Curvature.Pairing
import ComplexGeometry.Surface.Intersection.Positive.Strictness
import ComplexGeometry.Surface.Period.Pointwise.Strictness
import ComplexGeometry.Surface.Period.Trace.ComparisonTheorem
import ComplexGeometry.Surface.Period.Trace.IndexCriterion
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Positive integral square on the blowup
-/

@[expose] public noncomputable section

open TopologicalSpace ComplexGeometry Complex Filter Function Set TauCeti ContinuousAlternatingMap
open scoped Topology ContDiff Manifold TauCeti.ComplexManifold
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry.SurfaceAnalysis.Potentials
namespace ComplexGeometry.SurfaceAnalysis.Curvature
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]

open RiemannSphere PointBlowup LineCocycle Module
variable [T2Space M] [CompactSpace M] [ConnectedSpace M]
  (e : E ≃L[ℂ] ℂ × ℂ) (p : M) (q : PointBlowup e p)

theorem integrated_lift_positive
    (hq : ∀ z, exceptional e p z ≠ q)
    {ι : Type} (L : LineCocycle E M ι)
    (hL : 0 < L.intersectionNumber (finrank_eq_two e) L)
    (u : Weight (up e p q L)) :
    0 < integrated (PointBlowup e q) (finrank_eq_two e) u.form u.form := by
  let h := finrank_eq_two e
  let a : Weight (firstMinus e p q) := (weight_exists _).some
  let b : Weight (secondMinus e p q) := (weight_exists _).some
  let r := forms (M:=PointBlowup e q) h
  have he : r.holds (firstMinus e p q).eulerClass a.form := ⟨_,_,a,rfl,rfl⟩
  have hf : r.holds (secondMinus e p q).eulerClass b.form := ⟨_,_,b,rfl,rfl⟩
  have hu : r.holds (up e p q L).eulerClass u.form := ⟨_,_,u,rfl,rfl⟩
  have hm : (secondMinus e p q).intersectionNumber h (firstMinus e p q) = 0 :=
    (intersectionNumber_comm _ _ _).trans (mixed_square _ _ _)
  obtain ⟨k,g,hg⟩ := exists_family (E:=E) (M:=PointBlowup e q)
  have ht := traces_of_index g h hg (scalar_index_zero g h hg)
  have hn := integrated_strict h (r.closed he) (r.closed hf) a.invariant b.invariant
    (values g) hg ht (exceptional_independent e p q hq a b)
  have hneg := (r.integralMatch h).exceptional_strict he hf
    (first_square e p q) (second_square e p q) (mixed_square e p q) hm hn
  have hx : (firstMinus e p q).intersectionNumber h (up e p q L) = 0 :=
    (intersectionNumber_comm _ _ _).trans (up_first e p q L)
  have hx' := (r.integralMatch h).proportional he (first_square e p q) hu hu
    (up_first e p q L) hx
  rw [hx']
  apply mul_pos (neg_pos.mpr hneg)
  apply Int.cast_pos.mpr
  change 0 < (up e p q L).intersectionNumber (finrank_eq_two e) (up e p q L)
  rwa [up_pair]

end ComplexGeometry.SurfaceAnalysis.Curvature
