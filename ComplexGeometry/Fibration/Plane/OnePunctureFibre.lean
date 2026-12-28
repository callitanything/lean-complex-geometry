module

public import ComplexGeometry.Fibration.Plane.OnePuncture
public import ComplexGeometry.Fibration.Tube.Filling.FilledProjection
public import ComplexGeometry.Topology.FibreBundle.Restriction.RankOneProjection
public import ComplexGeometry.Topology.FibreBundle.Restriction.TubeFibreSurjectivity
public import ComplexGeometry.Fibration.LocalProduct.RegularProducts
public import ComplexGeometry.AnalyticSet.Complement.AnalyticSetPaths

/-!
# First homology over a plane with at most one critical value
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (b : B)
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [PreconnectedSpace M]
  [T2Space M] (e : B ≃ₜ ℂ) (hpr : IsProperMap p)
  {V : Opens B} (hv : ∀ y, y ∈ V ↔ y ≠ b)
  (hs : Surjective p) (a : V)

include hp hv hs e hpr in
theorem surjective_rationalHomology_fibre_of_one_puncture
    (hd : ∀ x, p x ∈ V → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (hc : IsPreconnected (p ⁻¹' {a.val})) :
    Surjective (RationalHomology.map (ContinuousMap.subtypeVal (p ⁻¹' {a.val})) 1) := by
  let : SecondCountableTopology B := e.secondCountableTopology
  let : ParacompactSpace B := e.paracompactSpace_iff.mpr inferInstance
  let : ContractibleSpace B := e.contractibleSpace_iff.mpr inferInstance
  let : CompactSpace ↥(p ⁻¹' {a.val}) :=
    isCompact_iff_compactSpace.mp (hpr.isCompact_preimage isCompact_singleton)
  let : LocallyPathConnectedSpace ↥(p ⁻¹' {a.val}) := locallyPathConnectedSpace_fibre_curve hp a
  let : ConnectedSpace ↥(p ⁻¹' {a.val}) := by
    apply isConnected_iff_connectedSpace.mp
    obtain ⟨x, hx⟩ := hs a
    exact ⟨⟨x, hx⟩, hc⟩
  let : PathConnectedSpace ↥(p ⁻¹' {a.val}) := PathConnectedSpace.of_locallyPathConnectedSpace
  let q : C(M, B) := ⟨p, hp.continuous⟩
  let k := tubeFibreHomeomorph hp.continuous a
  let : CompactSpace ↥(q.restrictPreimage V ⁻¹' {a}) := k.compactSpace
  let : PathConnectedSpace ↥(q.restrictPreimage V ⁻¹' {a}) := k.pathConnectedSpace
  obtain ⟨D⟩ := nonempty_planeCover_one_puncture e b hv a
  obtain ⟨hj, hz⟩ := surjective_and_exists_projection_ne_zero hp b hv hs a
  apply (surjective_subtypeVal_fibre_iff q a).mpr
  exact (hasLocalProducts_tube hp hpr hs hd).surjective_fibre_of_rank_one D _
    (firstBettiNumber_one_puncture e b hv) hj hz

end ComplexGeometry
