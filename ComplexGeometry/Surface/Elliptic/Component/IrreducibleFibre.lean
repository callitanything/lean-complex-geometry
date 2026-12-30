module

public import ComplexGeometry.Surface.Normalization.GenusOneAlternatives
public import ComplexGeometry.Surface.Normalization.IrreducibleGenus
public import ComplexGeometry.Surface.Elliptic.Component.PairIntersection

/-! # Normalizations of irreducible elliptic fibres -/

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

/-- The sole reduced component of an elliptic fibre has arithmetic genus one. -/
theorem sole_component_arithmetic_genus_one
    [Subsingleton ↥(divisorComponents (fibreDivisorSection f.holomorphic b))]
    (i : ↥(divisorComponents (fibreDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibres f.holomorphic b f.proper f.connected
    (D.component i).arithmeticGenus = 1 := by
  dsimp only
  let D := isCompactDivisor_of_connected_fibres f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  let : CompactSpace B := f.surjective.compactSpace f.holomorphic.continuous
  have hp : IsPreconnected (univ : Set B) :=
    f.surjective.range_eq ▸ isPreconnected_range f.holomorphic.continuous
  let : PreconnectedSpace B := ⟨hp⟩
  let : ConnectedSpace B := ⟨f.nonempty⟩
  obtain ⟨e,c,hd,_,hg⟩ := f.exists_regularFibre
  have hcan := D.canonical_degree_of_genus_one f.holomorphic b f.connected f.dimension e c hd hg
  exact (D.fibre_component_of_irreducible f.holomorphic b f.dimension hcan i).2

omit [CompactSpace X] [T2Space X] in
/-- In the one-component case its support is the support of the whole fibre. -/
theorem sole_component_eq_fibre
    [Subsingleton ↥(divisorComponents (fibreDivisorSection f.holomorphic b))]
    (i : ↥(divisorComponents (fibreDivisorSection f.holomorphic b))) :
    i.val = p ⁻¹' {b} := by
  let D := isCompactDivisor_of_connected_fibres f.holomorphic b f.proper f.connected
  ext x
  rw [← fibreDivisor_support f.holomorphic b, ← D.hypersurface.iUnion_components]
  simp only [mem_iUnion]
  constructor
  · intro hx
    exact ⟨i,hx⟩
  · rintro ⟨j,hj⟩
    exact (Subsingleton.elim j i) ▸ hj

/-- The reduced support of a one-component elliptic fibre is either smooth,
with normalization of genus one, or has a unique defect-one singularity.
In the latter case its normalization has genus zero and the singular point
has one or two branches. -/
theorem sole_component_normalization_alternatives
    [Subsingleton ↥(divisorComponents (fibreDivisorSection f.holomorphic b))]
    (i : ↥(divisorComponents (fibreDivisorSection f.holomorphic b)))
    {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ∞ Y]
    [T2Space Y] [ConnectedSpace Y] {ν : Y → X}
    (hν : IsCurveNormalization E (p ⁻¹' {b}) ν) :
    (IsSmoothHypersurface ℂ E (p ⁻¹' {b}) ∧ curveGenus Y = 1) ∨
    (curveGenus Y = 0 ∧ ∃! x,
      x ∈ (p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b}) ∧ hν.delta x = 1 ∧
      (∀ y, y ∈ (p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b}) → y = x) ∧
      (Nat.card ↥(ν ⁻¹' {x}) = 1 ∨ Nat.card ↥(ν ⁻¹' {x}) = 2 ∧
        IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x)) := by
  let D := isCompactDivisor_of_connected_fibres f.holomorphic b f.proper f.connected
  have he := f.sole_component_eq_fibre b i
  have hr : (D.component i).reducedLine.IsReducedSection
      (D.component i).reducedSection (p ⁻¹' {b}) :=
    he ▸ (D.component i).isReduced_reducedSection
  have hg := f.sole_component_arithmetic_genus_one b i
  by_cases hs : IsSmoothHypersurface ℂ E (p ⁻¹' {b})
  · left
    exact ⟨hs, (hν.genus_one_alternatives f.dimension hr hg).resolve_right
      (fun h ↦ h.1 hs) |>.2.1⟩
  · right
    exact hν.genus_one_singular_structure f.dimension hr hg hs

/-- A one-component elliptic fibre has a connected normalization with the
arithmetic-genus-one alternatives. -/
theorem exists_sole_component_normalization
    [Subsingleton ↥(divisorComponents (fibreDivisorSection f.holomorphic b))] :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y)
      (_ : IsManifold 𝓘(ℂ) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (_ : ConnectedSpace Y) (ν : Y → X),
      ∃ hν : IsCurveNormalization E (p ⁻¹' {b}) ν,
        (IsSmoothHypersurface ℂ E (p ⁻¹' {b}) ∧ curveGenus Y = 1) ∨
        (curveGenus Y = 0 ∧ ∃! x,
          x ∈ (p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b}) ∧ hν.delta x = 1 ∧
          (∀ y, y ∈ (p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b}) → y = x) ∧
          (Nat.card ↥(ν ⁻¹' {x}) = 1 ∨ Nat.card ↥(ν ⁻¹' {x}) = 2 ∧
            IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x)) := by
  let D := isCompactDivisor_of_connected_fibres f.holomorphic b f.proper f.connected
  obtain ⟨x,hx⟩ := f.surjective b
  have hx' : x ∈ p ⁻¹' {b} := hx
  have hz : (fibreDivisorSection f.holomorphic b).val x = 0 := by
    have : x ∈ {y | (fibreDivisorSection f.holomorphic b).val y = 0} := by
      rw [fibreDivisor_support]; exact hx'
    exact this
  obtain ⟨i,hi⟩ := D.exists_component hz
  have he := f.sole_component_eq_fibre b i
  obtain ⟨Y,_,_,_,_,_,_,ν,hν⟩ :=
    (D.component i).isReduced_reducedSection.exists_connected_normalization f.dimension i.property.1.1
  have hν' : IsCurveNormalization E (p ⁻¹' {b}) ν := he ▸ hν
  exact ⟨Y,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    ν,hν',f.sole_component_normalization_alternatives b i hν'⟩

end ComplexGeometry.IsEllipticFibration
