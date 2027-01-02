module

import ComplexGeometry.Fibration.DirectImage.RankOne.IsolatedDirectFrame
import ComplexGeometry.Fibration.RegularValue.CodiscreteRegular
public import ComplexGeometry.Fibration.DirectImage.Frame.RegularFiberDimension
public import ComplexGeometry.LineBundle.Sheaf.Basic

/-!
# Rank-one direct images including all singular fibers

The hypothesis on the dimension can be checked on regular fibers
only, or outside a specified closed discrete exceptional set.
The source and target manifolds are in `Type`, as required by the direct-image comparison.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory

variable {E ι : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {L : LineCocycle E M ι} {b : B} {U : Opens B} {c : ℂ → M}

variable [T2Space M] [PreconnectedSpace M]

/-- For a proper holomorphic map from a Hausdorff preconnected complex manifold to a
complex curve, the direct image is a line bundle when fibers outside a closed discrete set
are regular and their section spaces have dimension one. The manifolds are in `Type` as
required by the direct-image comparison. -/
theorem exists_directImageLine_off_discrete (hpr : IsProperMap p)
    {S : Set B} (hc : IsClosed S) (hS : IsDiscrete S)
    (hd : ∀ b ∉ S, ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (hr : ∀ b, ∀ hb : b ∉ S, regularFiberSectionDimension hp L b (hd b hb) = 1) :
    ∃ A : LineCocycle ℂ B B, Nonempty
      (A.moduleSheaf ≅ (holomorphicPushforward hp).obj L.moduleSheaf) := by
  apply exists_directImageLine_of_generic_rank_one hp hpr
  have hn : Sᶜ ∈ Filter.codiscrete B := compl_mem_codiscrete_iff.mpr ⟨hc, hS⟩
  filter_upwards [hn] with b hb
  exact ⟨hd b hb, hr b hb⟩

/-- For a proper holomorphic map from a Hausdorff preconnected complex manifold to a
complex curve, the direct image is a line bundle when every regular fiber has a
one-dimensional section space. The manifolds are in `Type` as required by the
direct-image comparison. -/
theorem exists_directImageLine_of_regular_rank_one (hpr : IsProperMap p)
    (hr : ∀ b, ∀ hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
      regularFiberSectionDimension hp L b hd = 1) :
    ∃ A : LineCocycle ℂ B B, Nonempty
      (A.moduleSheaf ≅ (holomorphicPushforward hp).obj L.moduleSheaf) := by
  apply exists_directImageLine_of_generic_rank_one hp hpr
  filter_upwards [eventually_regularValue_curve hp hpr.isClosedMap] with b hb
  exact ⟨hb, hr b hb⟩

end ComplexGeometry.LineCocycle
