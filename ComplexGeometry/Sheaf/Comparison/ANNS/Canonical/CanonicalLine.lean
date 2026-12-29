module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Canonical.TopForm

/-!
# Identifying the top exterior power with the canonical line
-/

@[expose] public section

open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory Opposite
noncomputable section

namespace ComplexGeometry.ANNSComparison

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
theorem inCoord {p x : M} (hp : x ∈ (chartAt E p).source) :
    x ∈ ((ComplexGeometry.ANNSComparison.pure E M e).coord p).source := by
  change x ∈ ((chartAt E p).transHomeomorph e.toHomeomorph).source
  rwa [OpenPartialHomeomorph.transHomeomorph_source]

theorem tangent_det (p q x : M) (hp : x ∈ (chartAt E p).source)
    (hq : x ∈ (chartAt E q).source) :
    ((Tangent.bundle (ComplexGeometry.ANNSComparison.pure E M e)).data.transition p q x).val.det =
      transition E p q x := by
  rw [← Matrix.det_mulVecLin]
  refine Eq.trans ?_ (det_in_transferred_chart E M e p q x hp hq)
  apply congrArg LinearMap.det
  apply LinearMap.ext
  intro v
  exact Tangent.coordinate (ComplexGeometry.ANNSComparison.pure E M e) q p (inCoord E M e hq) (inCoord E M e hp) v

def omegaMatch : PresentationMatch (canonicalLine E M)
    (Tangent.forms (ComplexGeometry.ANNSComparison.pure E M e) n).data where
  slot := ⟨0, by simp⟩
  uniq := by intro k; apply Fin.ext; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (lt_of_lt_of_eq k.isLt (Nat.choose_self n)))
  index i := i
  source _ _ h := inCoord E M e h
  factor i j x hi hj v := by
    let b := ComplexGeometry.ANNSComparison.pure E M e
    have eq := top_read M (Tangent.cotangent b).data (i := i) (j := j) (x := x)
      (inCoord E M e hi) (inCoord E M e hj) v
    rw [HolBundle.Presentation.Dual.det (Tangent.bundle b).data (i := j) (j := i)
      (inCoord E M e hj) (inCoord E M e hi), tangent_det E M e i j x hi hj] at eq
    exact congrFun eq ⟨0, by simp⟩

/-- Identification of the top holomorphic forms with the sheaf of canonical sections. -/
def canonicalIso : Tangent.omega (ComplexGeometry.ANNSComparison.pure E M e) n ≅
    changeBase E M e (canonicalLine E M).moduleSheaf :=
  (omegaMatch E M e).matchIso

end ComplexGeometry.ANNSComparison
