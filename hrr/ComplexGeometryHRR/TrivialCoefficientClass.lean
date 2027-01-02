module

public import ComplexGeometryHRR.TrivialCoefficient
public import ANNS.ChapterIII.TrivialPresentation
public import AtiyahSinger.Topology.KZeroRing

@[expose] public section

/-! The actual product line is the unit in complex K theory. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Bundle
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] (A : Atlas X)

private theorem class_of_equal_topology (F : X → Type)
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    (t₁ t₂ : TopologicalSpace (TotalSpace Unit F)) (h : t₁ = t₂)
    (i₁ : letI := t₁; IsFiniteRank F) (i₂ : letI := t₂; IsFiniteRank F) :
    (letI := t₁; letI := i₁; ComplexBundle.kZeroClass F) =
      (letI := t₂; letI := i₂; ComplexBundle.kZeroClass F) := by
  subst t₂
  rfl

theorem product_line_coefficient_one :
    coefficient_class (HolBundle.ProductBundle.bundle A 1) = (1 : ComplexKZero X) := by
  have ht : modelTopology (H 1) (Bundle.Trivial X (H 1)) =
      ComplexBundle.trivialTopology (X := X) 1 := by
    simp only [modelTopology, ComplexBundle.trivialTopology, Bundle.Trivial.topologicalSpace,
      instTopologicalSpaceProd, induced_inf, induced_compose]
    rfl
  let P := HolBundle.ProductBundle.bundle A 1
  have he := class_of_equal_topology (Bundle.Trivial X (Fin 1 → ℂ))
    (modelTopology (H 1) (Bundle.Trivial X (H 1))) (ComplexBundle.trivialTopology (X := X) 1) ht
    (coefficient_finite P) (ComplexBundle.isFiniteRank_trivial (X := X) 1)
  change coefficient_class P = _
  rw [show coefficient_class P = (letI := ComplexBundle.trivialTopology (X := X) 1
      letI := ComplexBundle.isFiniteRank_trivial (X := X) 1
      ComplexBundle.kZeroClass (Bundle.Trivial X (Fin 1 → ℂ))) from he]
  exact ComplexBundle.kZeroClass_trivial 1

end IndexInterop
