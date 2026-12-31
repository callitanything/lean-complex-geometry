module

public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
public import ComplexGeometry.Surface.Fibration.Divisor.FiberGenusDivisibility
public import ComplexGeometry.Surface.Adjunction.SmoothCurveEuler
public import ComplexGeometry.Manifold.Embedding.EmbeddedDifferential

/-!
# The genus of the smooth support of an elliptic fiber with simple primitive equation
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold Metric
open scoped ContDiff Manifold Topology NNReal

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} (f : IsEllipticFibration E p) (b : B)

theorem IsEllipticFibration.arithmeticGenus_primitive :
    arithmeticGenus (primitiveFiberSection f.holomorphic f.surjective b) = 1 := by
  obtain ⟨e,c,hd,_,hg⟩ := f.exists_regularFiber
  let D := IsCompactDivisor.of_surjective_fiber f.holomorphic b f.surjective
  let := D.finite.fintype
  exact D.primitive_genus_one_of_genus_one f.holomorphic b f.connected e c hd hg

theorem IsEllipticFibration.genus_primitive
    (h : IsDefiningSection (primitiveFiberSection f.holomorphic f.surjective b) (p ⁻¹' {b}))
    (a : EmbeddedAtlas ℂ E (p ⁻¹' {b})) : a.genus = 1 := by
  let := a.chartedSpace
  let := a.isManifold
  have hk := f.proper.isCompact_preimage (isCompact_singleton (x := b))
  let := isCompact_iff_compactSpace.mp hk
  let := isConnected_iff_connectedSpace.mp (f.connected b)
  have h' : IsDefiningSection (primitiveFiberSection f.holomorphic f.surjective b)
      (range (Subtype.val : ↥(p ⁻¹' {b}) → X)) := by rw [Subtype.range_coe]; exact h
  have hg := h'.arithmeticGenus_eq_curveGenus f.dimension a.contMDiff_val
    Topology.IsEmbedding.subtypeVal a.injective_mfderiv_val
  rw [f.arithmeticGenus_primitive] at hg
  exact_mod_cast hg.symm

theorem IsEllipticFibration.exists_genus_one_atlas
    (h : IsDefiningSection (primitiveFiberSection f.holomorphic f.surjective b) (p ⁻¹' {b})) :
    ∃ a : EmbeddedAtlas ℂ E (p ⁻¹' {b}), a.genus = 1 := by
  obtain ⟨e,_⟩ := f.regular_genus
  let a := (h.isSmoothHypersurface e).embeddedAtlas
  exact ⟨a,f.genus_primitive b h a⟩

end ComplexGeometry
