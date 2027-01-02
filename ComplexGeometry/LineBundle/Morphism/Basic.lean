module

public import ComplexGeometry.LineBundle.Frame.LocalFrame
import ComplexGeometry.LineBundle.Tensor.Local
public import ComplexGeometry.LineBundle.Section.Operations

/-!
# Holomorphic maps of line bundles

The multiplier is stored in the two preferred frames. In fixed frames its
coefficient is the product with the target change of frame divided by the
source change. One can test regularity by acting on local sections.
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ ν : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  (L : LineCocycle E M ι) (K : LineCocycle E M κ)

/-- The line of fiberwise linear maps from the first bundle to the second. -/
abbrev homLine : LineCocycle E M (ι × κ) := (L.power (-1)).tensor K

/-- Holomorphic maps of the two lines over the identity. -/
abbrev Hom := ↥(L.homLine K).sections

theorem homLine_coeff (a : M → ℂ) (i : ι) (j : κ) (x : M) :
    (L.homLine K).coeff a (i, j) x =
      K.coeff a j x / L.factor (L.indexAt x) i x := by
  simp only [homLine, coeff, tensor, power, zpow_neg, zpow_one, div_eq_mul_inv]
  ring

theorem mem_hom_iff_at_index {a : M → ℂ} :
    a ∈ (L.homLine K).sections ↔ ∀ x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞
      (fun y ↦ K.coeff a (K.indexAt x) y / L.factor (L.indexAt y) (L.indexAt x) y) x := by
  rw [(L.homLine K).mem_sections_iff_at_index]
  change (∀ x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞
      ((L.homLine K).coeff a (L.indexAt x, K.indexAt x)) x) ↔ _
  have he (x : M) : (L.homLine K).coeff a (L.indexAt x, K.indexAt x) =
      (fun y ↦ K.coeff a (K.indexAt x) y / L.factor (L.indexAt y) (L.indexAt x) y) := by
    funext y
    exact L.homLine_coeff K a (L.indexAt x) (K.indexAt x) y
  simp only [he]

theorem hom_mul_mem {a s : M → ℂ} (ha : a ∈ (L.homLine K).sections)
    (hs : s ∈ L.sections) : (fun y ↦ a y * s y) ∈ K.sections := by
  apply K.mem_sections_iff_at_index.mpr
  intro x
  have h₁ := (L.mem_hom_iff_at_index K).mp ha x
  have h₂ := L.mem_sections_iff_at_index.mp hs x
  apply (h₁.mul h₂).congr_of_eventuallyEq
  filter_upwards [(L.domain (L.indexAt x)).isOpen.mem_nhds (L.mem_domain x)] with y hy
  have hn := L.factor_ne_zero (L.mem_domain y) hy
  simp only [coeff, Pi.mul_apply]
  field_simp

theorem hom_mul_mem_on {a : M → ℂ} (ha : a ∈ (L.homLine K).sections)
    {U : Opens M} (s : L.sectionsOn U) :
    (fun y : U ↦ a y.val * s.val y) ∈ K.sectionsOn U := by
  have hr : (a ∘ Subtype.val) ∈ ((L.restrict U).homLine (K.restrict U)).sections := by
    exact ((L.homLine K).toOpen U ⟨a, ha⟩).property
  exact (L.restrict U).hom_mul_mem (K.restrict U) hr s.property

/-- It suffices to test the images of local generators. -/
theorem mem_hom_iff_localFrame {a : M → ℂ} :
    a ∈ (L.homLine K).sections ↔ ∀ i, (fun y : L.domain i ↦
      a y.val * (L.localFrame (le_refl (L.domain i))).val y) ∈ K.sectionsOn (L.domain i) := by
  rw [(L.power (-1)).mem_tensor_sections_iff K]
  apply forall_congr'
  intro i
  have he : (L.power (-1)).coeff a i ∘ Subtype.val =
      (fun y : L.domain i ↦ a y.val * (L.localFrame (le_refl (L.domain i))).val y) := by
    funext x
    simp only [coeff, power, zpow_neg, zpow_one, Function.comp_apply, localFrame_apply]
    rw [L.factor_inv (L.mem_domain x.val) x.property]
    ring
  change ((L.power (-1)).coeff a i ∘ (Subtype.val : L.domain i → M) ∈ K.sectionsOn (L.domain i)) ↔ _
  rw [he]

theorem mem_hom_iff_sectionsOn {a : M → ℂ} :
    a ∈ (L.homLine K).sections ↔ ∀ U (s : L.sectionsOn U),
      (fun y : U ↦ a y.val * s.val y) ∈ K.sectionsOn U := by
  constructor
  · intro ha U s
    exact L.hom_mul_mem_on K ha s
  · intro h
    apply (L.mem_hom_iff_localFrame K).mpr
    intro i
    exact h (L.domain i) (L.localFrame le_rfl)

end ComplexGeometry.LineCocycle
