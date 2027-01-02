module

public import ANNS.ChapterIII.CompactDolbeaultHodge
public import ANNS.ChapterIII.BundleBaseChange
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Presentation
public import ComplexGeometry.Manifold.Hermitian.CoordinatesInternal
public import ComplexGeometry.Sheaf.Comparison.ANNS.Form.Bundle

/-! # Bundle forms in arbitrary linear coordinates -/

public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.HermitianMetric
open ANNS.ChapterIII ANNS.ChapterIII.Bidegree
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open ComplexGeometry.ANNSComparison TopologicalSpace HolBundle HolBundle.Presentation FormComparison
open scoped Manifold ContDiff ComplexConjugate ComplexOrder TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {p q r : ℕ} [CompactSpace M] [T2Space M]

section ArbitraryCoordinates
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
  {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : Presentation (coordinateAtlas E M e) V r}

omit [T2Space M] in
/-- A mixed form has compact support on a compact manifold, in any coordinate presentation. -/
theorem compact_mixed_of_coordinates (v : P.MixedForm ⊤) : Hodge.Compact v :=
  ⟨Set.univ, isCompact_univ, fun _ _ h ↦ (h trivial).elim⟩

variable [MeasurableSpace M] [BorelSpace M]

/-- The adjoint identity for a bundle presentation in arbitrary linear coordinates. -/
theorem l2_dbar_of_coordinates (G : Fundamental.Metric (pure E M e)) (h : P.Metric)
    (u : P.Form ⊤ p q) (w : P.Form ⊤ p (q + 1)) :
    Hodge.l2 G h (P.asMixed ⊤ p (q + 1) (P.dbar ⊤ p q u)) (P.asMixed ⊤ p (q + 1) w) =
      Hodge.l2 G h (P.asMixed ⊤ p q u) (P.asMixed ⊤ p q (Hodge.dagger G h p q w)) := by
  have hk := Hodge.anti_formal G h (P.asMixed ⊤ p (q + 1) w) (P.asMixed ⊤ p q u)
    (Or.inl (compact_mixed_of_coordinates e _))
  rw [← Hodge.dagger_mixed] at hk
  rw [Hodge.l2_symm, Hodge.l2_symm G h (P.asMixed ⊤ p q u)]
  exact congrArg _ hk.symm

end ArbitraryCoordinates

variable [MeasurableSpace M] [BorelSpace M]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E M)} (hf : HasFrames E M N r)

section ArbitraryCoordinates
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
  {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (ComplexTangent.H r) V)]
  {P : Presentation (coordinateAtlas E M e) V r}

/-- The orthogonal decomposition for any coordinate presentation and fundamental metric. -/
theorem presentation_decomposition_of_coordinates (G : Fundamental.Metric (pure E M e))
    (h : P.Metric) (p q : ℕ) :
    FiniteDimensional ℂ (Hodge.harmonic G h p q) ∧
      IsCompl (Hodge.harmonic G h p q) (Hodge.exactForms P p q ⊔ Hodge.coexactForms G h p q) ∧
      Disjoint (Hodge.exactForms P p q) (Hodge.coexactForms G h p q) ∧
      Hodge.Orthogonal G h p q (Hodge.harmonic G h p q) (Hodge.exactForms P p q) ∧
      Hodge.Orthogonal G h p q (Hodge.harmonic G h p q) (Hodge.coexactForms G h p q) ∧
      Hodge.Orthogonal G h p q (Hodge.exactForms P p q) (Hodge.coexactForms G h p q) := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, -⟩ := Hodge.theorem_2_120 G h p q
  exact ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩

/-- The orthogonal decomposition for the framed bundle in any linear coordinates. -/
theorem bundle_decomposition_of_coordinates
    (G : Fundamental.Metric (pure E M e))
    (h : (framedBundle E M e N hf).data.Metric) (p q : ℕ) :
    let P := (framedBundle E M e N hf).data
    FiniteDimensional ℂ (Hodge.harmonic G h p q) ∧
      IsCompl (Hodge.harmonic G h p q) (Hodge.exactForms P p q ⊔ Hodge.coexactForms G h p q) ∧
      Disjoint (Hodge.exactForms P p q) (Hodge.coexactForms G h p q) ∧
      Hodge.Orthogonal G h p q (Hodge.harmonic G h p q) (Hodge.exactForms P p q) ∧
      Hodge.Orthogonal G h p q (Hodge.harmonic G h p q) (Hodge.coexactForms G h p q) ∧
      Hodge.Orthogonal G h p q (Hodge.exactForms P p q) (Hodge.coexactForms G h p q) :=
  presentation_decomposition_of_coordinates e G h p q

end ArbitraryCoordinates

end ComplexGeometry.HermitianMetric
