module

public import ComplexGeometry.LineBundle.Morphism.HomAction

/-!
# Isomorphisms of line bundles over the same complex manifold

A holomorphic multiplier gives an isomorphism exactly when it never
vanishes. The two presentations may have unrelated indexing sets.
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ ν : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- A nowhere vanishing section of the line of fiberwise maps. -/
@[ext]
structure Iso (L : LineCocycle E M ι) (K : LineCocycle E M κ) where
  /-- Holomorphic multiplier in the forward direction. -/
  hom : L.Hom K
  ne_zero : ∀ x, hom.val x ≠ 0

variable
  {L : LineCocycle E M ι} {K : LineCocycle E M κ} {N : LineCocycle E M ν}

theorem inv_mem_hom (a : L.Hom K) (ha : ∀ x, a.val x ≠ 0) :
    (fun x ↦ (a.val x)⁻¹) ∈ (K.homLine L).sections := by
  apply (K.mem_hom_iff_at_index L).mpr
  intro x
  have h := (L.mem_hom_iff_at_index K).mp a.property x
  have hn : K.coeff a.val (K.indexAt x) x / L.factor (L.indexAt x) (L.indexAt x) x ≠ 0 := by
    simpa [LineCocycle.coeff, L.self _ _ (L.mem_domain x), K.self _ _ (K.mem_domain x)] using ha x
  apply (h.inv₀ hn).congr_of_eventuallyEq
  filter_upwards [((L.domain (L.indexAt x)).isOpen.inter (K.domain (K.indexAt x)).isOpen).mem_nhds
    ⟨L.mem_domain x, K.mem_domain x⟩] with y hy
  have hl := L.factor_ne_zero (L.mem_domain y) hy.1
  have hk := K.factor_ne_zero (K.mem_domain y) hy.2
  simp only [LineCocycle.coeff]
  field_simp

namespace Iso

/-- The identity isomorphism. -/
def refl (L : LineCocycle E M ι) : L.Iso L :=
  ⟨Hom.identity L, by
    intro x
    simp
  ⟩

/-- Invert an isomorphism pointwise. -/
def symm (e : L.Iso K) : K.Iso L :=
  ⟨⟨_, inv_mem_hom e.hom e.ne_zero⟩, by
    intro x
    exact inv_ne_zero (e.ne_zero x)
  ⟩

/-- Consecutive changes of line presentation. -/
def trans (e : L.Iso K) (g : K.Iso N) : L.Iso N :=
  ⟨g.hom.comp e.hom, by
    intro x
    exact mul_ne_zero (g.ne_zero x) (e.ne_zero x)
  ⟩

@[simp]
theorem symm_hom_apply (e : L.Iso K) (x : M) :
    e.symm.hom.val x = (e.hom.val x)⁻¹ := by
  rfl

@[simp]
theorem trans_hom_apply (e : L.Iso K) (g : K.Iso N) (x : M) :
    (e.trans g).hom.val x = g.hom.val x * e.hom.val x := by
  rfl

@[simp]
theorem symm_comp (e : L.Iso K) : e.symm.hom.comp e.hom = Hom.identity L := by
  apply Subtype.ext
  funext x
  change (e.hom.val x)⁻¹ * e.hom.val x = 1
  exact inv_mul_cancel₀ (e.ne_zero x)

@[simp]
theorem comp_symm (e : L.Iso K) : e.hom.comp e.symm.hom = Hom.identity K := by
  apply Subtype.ext
  funext x
  change e.hom.val x * (e.hom.val x)⁻¹ = 1
  exact mul_inv_cancel₀ (e.ne_zero x)

/-- Pull back an isomorphism along a holomorphic map. -/
def pullback (e : L.Iso K) {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace X] [ChartedSpace F X] {f : X → M}
    (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ f) :
    (L.pullback hf).Iso (K.pullback hf) :=
  ⟨e.hom.pullback hf, by
    intro x
    exact e.ne_zero (f x)
  ⟩

/-- The isomorphism on global sections over the holomorphic function ring. -/
def sectionsEquiv (e : L.Iso K) : L.sections ≃ₗ[HolomorphicFunction E M] K.sections :=
  LinearEquiv.ofLinearMap e.hom.mapSections e.symm.hom.mapSections (by
    ext s x
    change e.hom.val x * ((e.hom.val x)⁻¹ * s.val x) = s.val x
    rw [← mul_assoc, mul_inv_cancel₀ (e.ne_zero x), one_mul]
  ) (by
    ext s x
    change (e.hom.val x)⁻¹ * (e.hom.val x * s.val x) = s.val x
    rw [← mul_assoc, inv_mul_cancel₀ (e.ne_zero x), one_mul]
  )

@[simp]
theorem sectionsEquiv_apply (e : L.Iso K) (s : L.sections) (x : M) :
    (e.sectionsEquiv s).val x = e.hom.val x * s.val x := by
  rfl

/-- The complex-linear comparison for dimension calculations. -/
def sectionsEquivComplex (e : L.Iso K) : L.sections ≃ₗ[ℂ] K.sections :=
  e.sectionsEquiv.restrictScalars ℂ

theorem finrank_eq (e : L.Iso K) :
    Module.finrank ℂ L.sections = Module.finrank ℂ K.sections := by
  exact e.sectionsEquivComplex.finrank_eq

end Iso

end ComplexGeometry.LineCocycle
