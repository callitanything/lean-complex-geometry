module

public import ComplexGeometry.LineBundle.Section.Operations
public import ComplexGeometry.LineBundle.Section.Restriction

/-!
# Working in one factor of a tensor product

In a fixed frame of the first bundle, the coefficient of a tensor section
is a section of the second bundle on the corresponding open. This also
characterizes the tensor sections. The preferred frames of the second
bundle are unchanged.
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  (L : LineCocycle E M ι)
  {κ : Type*} (K : LineCocycle E M κ)

theorem tensor_coeff (s : M → ℂ) (i : ι) (j : κ) (x : M) :
    (L.tensor K).coeff s (i, j) x = K.coeff (L.coeff s i) j x := by
  simp [coeff, tensor]
  ring

theorem mem_tensor_sections_iff {s : M → ℂ} :
    s ∈ (L.tensor K).sections ↔ ∀ i, L.coeff s i ∘ Subtype.val ∈ K.sectionsOn (L.domain i) := by
  constructor
  · intro hs i
    apply (K.restrict (L.domain i)).mem_sections_iff_at_index.mpr
    intro x
    have hx : x.val ∈ (L.tensor K).domain (i, K.indexAt x.val) :=
      ⟨x.property, K.mem_domain x.val⟩
    have hh := ((L.tensor K).mem_sections_iff.mp hs (i, K.indexAt x.val) x.val hx).contMDiffAt
      (((L.tensor K).domain (i, K.indexAt x.val)).isOpen.mem_nhds hx)
    have he : (L.tensor K).coeff s (i, K.indexAt x.val) =
        K.coeff (L.coeff s i) (K.indexAt x.val) := by
      funext y
      exact L.tensor_coeff K s i (K.indexAt x.val) y
    rw [he] at hh
    exact contMDiffAt_subtype_iff.mpr hh
  · intro hs
    apply (L.tensor K).mem_sections_iff_at_index.mpr
    intro x
    let i := L.indexAt x
    let u : L.domain i := ⟨x, L.mem_domain x⟩
    have hh := ((K.restrict (L.domain i)).mem_sections_iff_at_index.mp (hs i)) u
    have hh' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞
        ((K.coeff (L.coeff s i) (K.indexAt x)) ∘ Subtype.val) u := hh
    have hh'' := contMDiffAt_subtype_iff.mp hh'
    change ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞
      ((L.tensor K).coeff s (i, K.indexAt x)) x
    have he : (L.tensor K).coeff s (i, K.indexAt x) =
        K.coeff (L.coeff s i) (K.indexAt x) := by
      funext y
      exact L.tensor_coeff K s i (K.indexAt x) y
    rw [he]
    exact hh''

/-- Evaluate in the first frame while retaining the second bundle. -/
def tensorCoeffOn (i : ι) : (L.tensor K).sections →ₗ[ℂ] K.sectionsOn (L.domain i) where
  toFun s := ⟨_, (L.mem_tensor_sections_iff K).mp s.property i⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    funext x
    simp [coeff, mul_add]
  map_smul' := by
    intro c a
    apply Subtype.ext
    funext x
    simp [coeff, mul_left_comm]

@[simp]
theorem tensorCoeffOn_apply (i : ι) (s : (L.tensor K).sections) (x : L.domain i) :
    (L.tensorCoeffOn K i s).val x = L.coeff s.val i x.val := by
  rfl

/-- Holomorphic base change commutes with tensor products. -/
theorem pullback_tensor {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace N] [ChartedSpace F N] {f : N → M}
    (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ f) :
    (L.tensor K).pullback hf = (L.pullback hf).tensor (K.pullback hf) := by
  cases L
  cases K
  rfl

/-- Holomorphic base change commutes with all integral powers. -/
theorem pullback_power {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace N] [ChartedSpace F N] {f : N → M}
    (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ f) (m : ℤ) :
    (L.power m).pullback hf = (L.pullback hf).power m := by
  cases L
  rfl

end ComplexGeometry.LineCocycle
