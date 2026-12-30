module

public import ComplexGeometry.Surface.Normalization.Branch.OrdinaryCusp
public import ComplexGeometry.Surface.Elliptic.Component.IrreducibleFibre

/-! # Local models of irreducible elliptic fibres -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry.IsEllipticFibration
open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (b : B)

/-- The unique singularity of a one-component elliptic fibre has either the
standard cusp model or the standard node model. -/
theorem sole_component_normalization_local_models
    [Subsingleton ↥(divisorComponents (fibreDivisorSection f.holomorphic b))]
    (i : ↥(divisorComponents (fibreDivisorSection f.holomorphic b)))
    {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ∞ Y]
    [T2Space Y] [ConnectedSpace Y] {ν : Y → X}
    (hν : IsCurveNormalization E (p ⁻¹' {b}) ν) :
    (IsSmoothHypersurface ℂ E (p ⁻¹' {b}) ∧ curveGenus Y = 1) ∨
    (curveGenus Y = 0 ∧ ∃! x,
      x ∈ (p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b}) ∧ hν.delta x = 1 ∧
      (∀ y, y ∈ (p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b}) → y = x) ∧
      (Nat.card ↥(ν ⁻¹' {x}) = 1 ∧ IsOrdinaryCuspAt E (p ⁻¹' {b}) x ∨
       Nat.card ↥(ν ⁻¹' {x}) = 2 ∧ IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x)) := by
  rcases f.sole_component_normalization_alternatives b i hν with hs | ⟨hg,x,⟨hx,hd,hu,hc⟩,huniq⟩
  · exact .inl hs
  · right
    have ha : IsAnalyticHypersurface E (p ⁻¹' {b}) := by
      let D := isCompactDivisor_of_connected_fibres f.holomorphic b f.proper f.connected
      rw [← fibreDivisor_support f.holomorphic b]
      exact D.hypersurface
    refine ⟨hg,x,⟨hx,hd,hu,?_⟩,?_⟩
    · rcases hc with h1 | h2
      · exact .inl ⟨h1,hν.cusp_of_one_branch_delta_one f.dimension ha x hd h1⟩
      · exact .inr h2
    · intro y hy
      exact hu y hy.1

/-- A one-component elliptic fibre admits a connected normalization with
smooth, nodal, or cuspidal reduced support. -/
theorem exists_sole_component_normalization_local_models
    [Subsingleton ↥(divisorComponents (fibreDivisorSection f.holomorphic b))] :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y)
      (_ : IsManifold 𝓘(ℂ) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (_ : ConnectedSpace Y) (ν : Y → X),
      ∃ hν : IsCurveNormalization E (p ⁻¹' {b}) ν,
        (IsSmoothHypersurface ℂ E (p ⁻¹' {b}) ∧ curveGenus Y = 1) ∨
        (curveGenus Y = 0 ∧ ∃! x,
          x ∈ (p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b}) ∧ hν.delta x = 1 ∧
          (∀ y, y ∈ (p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b}) → y = x) ∧
          (Nat.card ↥(ν ⁻¹' {x}) = 1 ∧ IsOrdinaryCuspAt E (p ⁻¹' {b}) x ∨
           Nat.card ↥(ν ⁻¹' {x}) = 2 ∧ IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x)) := by
  obtain ⟨Y,_,_,_,_,_,_,ν,hν,_⟩ := f.exists_sole_component_normalization b
  let D := isCompactDivisor_of_connected_fibres f.holomorphic b f.proper f.connected
  obtain ⟨x,hx⟩ := f.surjective b
  have hz : (fibreDivisorSection f.holomorphic b).val x = 0 := by
    have : x ∈ {y | (fibreDivisorSection f.holomorphic b).val y = 0} := by
      rw [fibreDivisor_support]; exact hx
    exact this
  obtain ⟨i,_⟩ := D.exists_component hz
  exact ⟨Y,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    ν,hν,f.sole_component_normalization_local_models b i hν⟩

end ComplexGeometry.IsEllipticFibration
