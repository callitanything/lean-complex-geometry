module

public import ComplexGeometry.LineBundle.Log.LogClass
public import ComplexGeometry.Sheaf.Constant.Holomorphic.Basic
import ComplexGeometry.LineBundle.Exponential.AnalyticLogCochain

/-!
# Integral cocycles as logarithms of the trivial line
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology ANNS.LineClass

namespace ComplexGeometry

namespace LineCocycle

variable (E : Type*) {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Every integral Čech cocycle yields a logarithm atlas with identity
transition functions. -/
theorem exists_logAtlas_trivial_integral
    {U : M → Opens M} (hU : ∀ x, x ∈ U x) (hu : iSup U = ⊤)
    (z : A (GX (TopCat.of M) ℤ) U 1) (hz : d (GX (TopCat.of M) ℤ) U 1 z = 0) :
    ∃ w : (trivial E M).LogAtlas,
      w.holomorphicClass =
        Sheaf.H.map (constantToHolomorphic E M (Int.castRingHom ℂ).toAddMonoidHom) 1
          (kappa (GX (TopCat.of M) ℤ) 1 hu (cl z hz)) := by
  classical
  let f := constantToHolomorphic E M (Int.castRingHom ℂ).toAddMonoidHom
  let c := cm U f 1 z
  have hc : d (holomorphicAdditiveSheaf E M) U 1 c = 0 := by
    dsimp [c]
    rw [d_cm, hz, map_zero]
  let w : (trivial E M).LogAtlas := {
    U := U
    mem := hU
    le := fun _ ↦ le_top
    log := HolomorphicCech.transition c
    regular := HolomorphicCech.regular_transition c
    exp := by
      intro i j x hi hj
      have hx : x ∈ meet (X := TopCat.of M) U ![i,j] := by
        intro k
        fin_cases k <;> assumption
      have hh := HolomorphicCech.transition_apply c ![i,j] ⟨x,hx⟩
      change HolomorphicCech.transition c i j x = _ at hh
      rw [hh]
      change (Exp ((show HolomorphicFunction E _ from cm U f 1 z ![i,j]) ⟨x,hx⟩)).val = 1
      rw [cm_apply, constantToHolomorphic_app]
      exact congrArg Units.val (exp_int _)
    add := HolomorphicCech.transition_add c hc }
  have he : w.cochain = c := by
    funext t
    change (show HolomorphicFunction E (meet (X := TopCat.of M) U t : Opens M) from w.cochain t) =
      (show HolomorphicFunction E (meet (X := TopCat.of M) U t : Opens M) from c t)
    ext x
    exact HolomorphicCech.transition_apply c t x
  refine ⟨w, ?_⟩
  change kappa (holomorphicAdditiveSheaf E M) 1 w.iSup_eq_top (cl w.cochain w.closed) = _
  have hcl : cl w.cochain w.closed = cl c hc := by
    simp only [he]
  rw [hcl]
  change kappa (holomorphicAdditiveSheaf E M) 1 _ (cl (cm U f 1 z) _) = _
  rw [← cl_cm, kappa_natural]

end LineCocycle

end ComplexGeometry
