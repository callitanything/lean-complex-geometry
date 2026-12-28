module

public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Tensor.Local
public import ComplexGeometry.Manifold.Canonical.Section.PowerModule

/-!
# Writing sections in the frames of the twisting line bundle

On each trivializing open a section of a line bundle is a holomorphic
function, and a section after twisting by `K^m` is a section of `K^m`.
Both change by the same multiplier on overlaps.
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  (L : LineCocycle E M ι)

omit [FiniteDimensional ℂ E] in
theorem mem_sections_iff_coeffOn {s : M → ℂ} :
    s ∈ L.sections ↔
      ∀ j, L.coeff s j ∘ Subtype.val ∈ canonicalPower E (L.domain j) 0 := by
  rw [L.mem_sections_iff]
  constructor
  · intro h j
    apply mem_canonicalPower_zero_iff.mpr
    intro x
    exact contMDiffAt_subtype_iff.mpr
      ((h j x.val x.property).contMDiffAt ((L.domain j).isOpen.mem_nhds x.property))
  · intro h j x hx
    have hh := (mem_canonicalPower_zero_iff.mp (h j)) (⟨x, hx⟩ : L.domain j)
    exact (contMDiffAt_subtype_iff.mp hh).contMDiffWithinAt

/-- Coordinates as degree-zero sections for the descent API. -/
def sectionCoeff (j : ι) :
    L.sections →ₗ[ℂ] canonicalPower E (L.domain j) 0 where
  toFun s := ⟨_, (L.mem_sections_iff_coeffOn).mp s.property j⟩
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

omit [FiniteDimensional ℂ E] in
@[simp]
theorem sectionCoeff_apply (j : ι) (s : L.sections) (x : L.domain j) :
    (L.sectionCoeff j s).val x = L.coeff s.val j x.val := by
  rfl

omit [FiniteDimensional ℂ E] in
theorem sectionCoeff_ext {s t : L.sections}
    (h : ∀ j, L.sectionCoeff j s = L.sectionCoeff j t) : s = t := by
  apply Subtype.ext
  funext x
  have he := congrFun (congrArg Subtype.val (h (L.indexAt x))) ⟨x, L.mem_domain x⟩
  simpa using he

theorem mem_twist_iff (m : ℤ) {s : M → ℂ} :
    s ∈ (L.twist m).sections ↔
      ∀ j, L.coeff s j ∘ Subtype.val ∈ canonicalPower E (L.domain j) m := by
  rw [L.mem_tensor_sections_iff]
  simp only [canonicalLine_sectionsOn]

/-- Keep the signed canonical power while computing in a chosen line-bundle frame. -/
def twistCoeff (m : ℤ) (j : ι) :
    (L.twist m).sections →ₗ[ℂ] canonicalPower E (L.domain j) m where
  toFun s := ⟨_, (L.mem_twist_iff m).mp s.property j⟩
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
theorem twistCoeff_apply (m : ℤ) (j : ι) (s : (L.twist m).sections) (x : L.domain j) :
    (L.twistCoeff m j s).val x = L.coeff s.val j x.val := by
  rfl

theorem twistCoeff_ext {m : ℤ} {s t : (L.twist m).sections}
    (h : ∀ j, L.twistCoeff m j s = L.twistCoeff m j t) : s = t := by
  apply Subtype.ext
  funext x
  have he := congrFun (congrArg Subtype.val (h (L.indexAt x))) ⟨x, L.mem_domain x⟩
  simpa using he

/-- Glue compatible signed canonical coefficients into a section of the twist. -/
theorem existsUnique_twist {m : ℤ} (s : ∀ j, canonicalPower E (L.domain j) m)
    (h : ∀ j k (y : M) (hj : y ∈ L.domain j) (hk : y ∈ L.domain k),
      (s k).val ⟨y, hk⟩ = L.factor j k y * (s j).val ⟨y, hj⟩) :
    ∃! t : (L.twist m).sections, ∀ j, L.twistCoeff m j t = s j := by
  let t : M → ℂ := fun y ↦ (s (L.indexAt y)).val ⟨y, L.mem_domain y⟩
  have ht : ∀ j (x : L.domain j), L.coeff t j x.val = (s j).val x := by
    intro j x
    exact (h (L.indexAt x.val) j x.val (L.mem_domain x.val) x.property).symm
  have hm : t ∈ (L.twist m).sections := by
    apply (L.mem_twist_iff m).mpr
    intro j
    have he : L.coeff t j ∘ Subtype.val = (s j).val := by
      funext x
      exact ht j x
    rw [he]
    exact (s j).property
  refine ⟨⟨t, hm⟩, ?_, ?_⟩
  · intro j
    apply Subtype.ext
    funext x
    exact ht j x
  · intro v hv
    apply L.twistCoeff_ext
    intro j
    rw [hv j]
    apply Subtype.ext
    funext x
    exact (ht j x).symm

end ComplexGeometry.LineCocycle
