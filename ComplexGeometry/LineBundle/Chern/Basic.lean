module

import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis
public import ANNS.ChapterII.FlatChernSingular
public import ComplexGeometry.LineBundle.Continuous.ContinuousFrame
public import ComplexGeometry.LineBundle.Presentation
import ComplexGeometry.LineBundle.Continuous.ContinuousRefinement

/-!
# Integral first Chern class of a holomorphic line bundle

Pass to the underlying continuous cocycle and use the exponential
sequence and the comparison with integral singular cohomology.
A point-indexed presentation removes the size constraint on the atlas.
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace ANNS.CousinData
open ANNS.AlgebraicTopology ANNS.ChapterII.ContinuousAtlas
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

namespace LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [ParacompactSpace M]
  (L : LineCocycle E M ι) (K : LineCocycle E M κ)

/-- The first Chern class in singular cohomology with integral coefficients. -/
def firstChern : SingularCohomology M ℤ 2 :=
  singularChern (X := TopCat.of M) L.centered.continuousCocycle

open ANNS.ChapterII.OrderedCech.TopologicalComparison in
theorem firstChern_eq_iff_gauge :
    L.firstChern = K.firstChern ↔ GaugeRelated L.continuousCocycle K.continuousCocycle := by
  have h := SingularEdge.sheafMap_bijective (X := TopCat.of M)
    (locallyContractible_of_real_model E M) ℤ 2
  rw [firstChern,firstChern,singularChern,singularChern,h.1.eq_iff,chern_eq_iff_gauge]
  have a := L.centeredIso.gaugeRelated
  have b := K.centeredIso.gaugeRelated
  exact ⟨fun h ↦ a.symm.trans (h.trans b),fun h ↦ a.trans (h.trans b.symm)⟩

/-- Two first Chern classes agree exactly when the line of homomorphisms is continuously trivial. -/
theorem firstChern_eq_iff :
    L.firstChern = K.firstChern ↔ (L.homLine K).IsContinuouslyTrivial :=
  (L.firstChern_eq_iff_gauge K).trans (L.gaugeRelated_iff K)

theorem Iso.firstChern_eq {L : LineCocycle E M ι} {K : LineCocycle E M κ}
    (e : L.Iso K) : L.firstChern = K.firstChern :=
  (L.firstChern_eq_iff_gauge K).mpr e.gaugeRelated

theorem firstChern_eq_singularChern {I : Type} (A : LineCocycle E M I) :
    A.firstChern = singularChern (X := TopCat.of M) A.continuousCocycle := by
  unfold firstChern singularChern
  exact congrArg _ ((chern_eq_iff_gauge (X := TopCat.of M) _ _).mpr A.centeredIso.gaugeRelated)

end LineCocycle

end ComplexGeometry
