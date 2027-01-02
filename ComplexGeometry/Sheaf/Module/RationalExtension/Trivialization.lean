module

public import ComplexGeometry.Sheaf.Period.Rational.TwistedCech
import ComplexGeometry.Sheaf.Period.Primitive.FixedCocycle
public import ComplexGeometry.Sheaf.Module.RationalExtension.PairFormulas

/-!
# Trivializing the rational cocycle with a lift of the unit
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RationalExtension

open CategoryTheory Opposite

variable {E : Type*} {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (T : RationalExtension X ι) {U V W : Opens X}

variable [IsManifold 𝓘(ℂ,E) ∞ X]

/-- A section over the constant one has negatives of its local first
coordinates as a primitive of the triangular transition. -/
theorem class_zero_of_lift_one (s : T.sections E ⊤) (hs : T.secondFunction s = 1) :
    rationalCechClass E T.cover T.cocycle T.closed = 0 := by
  apply (constantHolomorphicClass_eq_zero_iff_primitive (E := E)
    (Rat.castHom ℂ).toAddMonoidHom T.cover T.cocycle T.closed).mpr
  let j : X → (⊤ : Opens X) := fun p ↦ ⟨p,trivial⟩
  have hj : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ j :=
    (ContMDiff.subtypeVal_comp_iff _ _).mp contMDiff_id
  refine ⟨fun i p ↦ -T.first s.val i (j p), fun i p hp ↦ ?_, fun i k p hi hk ↦ ?_⟩
  · exact (((s.property (j p)).2 i hp).comp p (hj p)).neg
  · have hb : (s.val (j p)).2 = 1 :=
      congrArg (fun f : HolomorphicFunction E (⊤ : Opens X) ↦ f (j p)) hs
    change T.entry i k (j p) = -T.first s.val k (j p) - -T.first s.val i (j p)
    rw [T.first_change s.val (p := j p) hi hk, hb]
    ring

end ComplexGeometry.RationalExtension
