module

public import ComplexGeometry.Surface.Inoue.Family.Germ
public import ComplexGeometry.Manifold.Submersion.SubmersionAffine
public import ComplexGeometry.Manifold.Embedding.EmbeddedAtlas
public import ComplexGeometry.Manifold.UpperHalfPlane.UpperAtlas

/-!
# Upper atlases from horizontal germs along the fibres
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E F M B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] {π : M → B} {x : M}
  {A : ∀ b, EmbeddedAtlas F E (π ⁻¹' {b})} {f g : M → ℂ}

/-- A horizontal germ on the fibre through the given point. -/
def FibrewiseInoue (A : ∀ b, EmbeddedAtlas F E (π ⁻¹' {b})) (f : M → ℂ) (x : M) : Prop :=
  letI := (A (π x)).chartedSpace
  IsInoueGerm F (f ∘ Subtype.val) (⟨x,rfl⟩ : ↥(π ⁻¹' {π x}))

/-- One holomorphic function gives horizontal germs on the fibres
through all points of a neighbourhood. -/
def HasInoueBranchAt (A : ∀ b, EmbeddedAtlas F E (π ⁻¹' {b})) (x : M) : Prop :=
  ∃ f, ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f y ∧ FibrewiseInoue A f y

namespace FibrewiseInoue

theorem germ (h : FibrewiseInoue A f x) {b : B} (hx : π x = b) :
    letI := (A b).chartedSpace
    IsInoueGerm F (f ∘ Subtype.val) (⟨x,hx⟩ : ↥(π ⁻¹' {b})) := by
  subst b
  exact h

variable (H : ∀ b, letI := (A b).chartedSpace; IsInoueSurface F (π ⁻¹' {b}))

include H

theorem pos (h : FibrewiseInoue A f x) : 0 < (f x).im := by
  let := (A (π x)).chartedSpace
  have hh := (h.germ rfl).pos (H _)
  exact hh

theorem nonconstant (h : FibrewiseInoue A f x) :
    ¬ ∀ᶠ y in 𝓝[π ⁻¹' {π x}] x, f y = f x := by
  let := (A (π x)).chartedSpace
  rw [nhdsWithin_eq_map_subtypeVal (show x ∈ π ⁻¹' {π x} from rfl),eventually_map]
  exact (h.germ rfl).nonconstant (H _)

theorem transition (h : FibrewiseInoue A f x) (h' : FibrewiseInoue A g x) :
    ∃ a : RealUpperAffine, ∀ᶠ y in 𝓝[π ⁻¹' {π x}] x, f y = a.act (g y) := by
  let := (A (π x)).chartedSpace
  rw [nhdsWithin_eq_map_subtypeVal (show x ∈ π ⁻¹' {π x} from rfl)]
  simp only [eventually_map]
  exact (h.germ rfl).transition (H _) (h'.germ rfl)

end FibrewiseInoue

theorem exists_upperAtlas_of_inoue_branches {D : Type*} [NormedAddCommGroup D]
    [NormedSpace ℂ D] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    [IsManifold 𝓘(ℂ,E) ∞ M] [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ,D) ∞ B]
    (e : E ≃ₗ[ℂ] F × D) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,D) ∞ π)
    (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,D) π x))
    (H : ∀ b, letI := (A b).chartedSpace; IsInoueSurface F (π ⁻¹' {b}))
    (h : ∀ x, HasInoueBranchAt A x) :
    ∃ W : UpperAtlas 𝓘(ℂ,E) M, ∀ i x, x ∈ W.domain i → FibrewiseInoue A (W.w i) x := by
  unfold HasInoueBranchAt at h
  choose w hw using h
  choose U hU ho hm using fun x ↦ mem_nhds_iff.mp (hw x)
  refine ⟨⟨U,ho,hm,w,fun i _ hi ↦ (hU i hi).2.pos H,
    fun i _ hi ↦ (hU i hi).1,fun i x hi hc ↦ (hU i hi).2.nonconstant H
      (hc.filter_mono nhdsWithin_le_nhds),?_⟩,fun i _ hi ↦ (hU i hi).2⟩
  intro i j x hi hj
  refine RealUpperAffine.transition_of_submersion e hp (hd x) (hU i hi).1 (hU j hj).1
    ((hU j hj).2.nonconstant H) ?_
  filter_upwards [(ho i).eventually_mem hi,(ho j).eventually_mem hj] with y hy hy'
  exact (hU i hy).2.transition H (hU j hy').2

end ComplexGeometry
