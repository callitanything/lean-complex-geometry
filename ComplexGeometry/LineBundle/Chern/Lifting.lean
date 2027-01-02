module

import ComplexGeometry.LineBundle.Chern.PrimitiveFirstChern
import ComplexGeometry.Sheaf.Cohomology.CechTrivialization
public import ComplexGeometry.Sheaf.Comparison.Real.SingularHolomorphic
public import ComplexGeometry.LineBundle.Chern.Basic
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis

/-!
# Lifting integral classes to holomorphic lines
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.LineClass

namespace ComplexGeometry.LineCocycle

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [ParacompactSpace M]

open ANNS.AlgebraicTopology

variable (E M)

/-- An integral class whose holomorphic image vanishes is the first Chern
class of a holomorphic line, on a cover indexed by points. -/
theorem exists_firstChern_of_singularToHolomorphic_eq_zero (a : SingularCohomology M ℤ 2)
    (ha : singularToHolomorphic E M (Int.castAddHom ℂ) 2 a = 0) :
    ∃ L : LineCocycle E M M, L.firstChern = a := by
  let e := SingularEdge.sheaf (X := TopCat.of M) (locallyContractible_of_real_model E M) ℤ 2
  obtain ⟨U,hU,hu,z,hz,he,f,hf⟩ := exists_centered_cech_primitive
    (constantToHolomorphic E M (Int.castAddHom ℂ)) 1 (e.symm a) ha
  refine ⟨HolomorphicCech.lineOfPrimitive hU f hf,?_⟩
  rw [HolomorphicCech.firstChern_lineOfPrimitive hU f hf hu hz,he]
  exact e.apply_symm_apply a

theorem surjective_firstChern (h : Subsingleton (holomorphicCohomology E M 2)) :
    Surjective (fun L : LineCocycle E M M ↦ L.firstChern) :=
  fun a ↦ exists_firstChern_of_singularToHolomorphic_eq_zero E M a (h.elim _ _)

end ComplexGeometry.LineCocycle
