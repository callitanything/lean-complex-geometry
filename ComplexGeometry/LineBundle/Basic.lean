module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.Algebra.Structures
public import ComplexGeometry.Manifold.Function.Basic

/-!
# A presentation of a holomorphic line bundle

An indexed cover and its changes of frame determine the coefficient in any
fixed chart from the stored value in a preferred frame at each point.
Regularity is imposed only on the fixed-frame coefficients. The factors
are constrained only on the overlaps on which they have meaning.
-/

public noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

/-- Holomorphic transition functions for a line bundle.
`factor i j x` expresses frame `i` as a multiple of frame `j` at `x`. -/
structure LineCocycle (E M ι : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] where
  /-- Trivializing opens. -/
  domain : ι → Opens M
  /-- A preferred index at each point. -/
  indexAt : M → ι
  mem_domain : ∀ x, x ∈ domain (indexAt x)
  /-- Change of coefficient from frame `i` to frame `j`. -/
  factor : ι → ι → M → ℂ
  regular : ∀ i j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (factor i j) (↑(domain i) ∩ ↑(domain j))
  self : ∀ i x, x ∈ domain i → factor i i x = 1
  comp : ∀ i j k x, x ∈ domain i → x ∈ domain j → x ∈ domain k →
    factor i k x = factor j k x * factor i j x

namespace LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  (L : LineCocycle E M ι) {i j : ι} {x : M}

/-- The complex line with one global frame. -/
@[expose] def trivial (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] : LineCocycle E M Unit where
  domain _ := ⊤
  indexAt _ := ()
  mem_domain _ := Opens.mem_top _
  factor _ _ _ := 1
  regular _ _ := contMDiffOn_const
  self _ _ _ := rfl
  comp _ _ _ _ _ _ _ := (one_mul _).symm

theorem iSup_domain : iSup L.domain = ⊤ := by
  apply top_unique
  intro x hx
  exact Opens.mem_iSup.mpr ⟨L.indexAt x, L.mem_domain x⟩

theorem factor_ne_zero (hi : x ∈ L.domain i) (hj : x ∈ L.domain j) :
    L.factor i j x ≠ 0 := by
  intro hzero
  have h := L.comp i j i x hi hj hi
  rw [L.self i x hi, hzero, mul_zero] at h
  exact one_ne_zero h

theorem factor_inv (hi : x ∈ L.domain i) (hj : x ∈ L.domain j) :
    (L.factor i j x)⁻¹ = L.factor j i x := by
  have h := L.comp i j i x hi hj hi
  rw [L.self i x hi] at h
  field_simp [L.factor_ne_zero hi hj]
  simpa [mul_comm] using h

/-- Coefficient of a section in a fixed frame. -/
@[expose] def coeff (s : M → ℂ) (i : ι) (x : M) : ℂ := L.factor (L.indexAt x) i x * s x

/-- The coefficient in the preferred frame is the stored pointwise value. -/
@[simp]
theorem coeff_indexAt (s : M → ℂ) (x : M) : L.coeff s (L.indexAt x) x = s x := by
  simp [coeff, L.self _ _ (L.mem_domain x)]

/-- On an overlap, coefficients change by the transition factor. -/
theorem coeff_change (s : M → ℂ) (hi : x ∈ L.domain i) (hj : x ∈ L.domain j) :
    L.coeff s j x = L.factor i j x * L.coeff s i x := by
  unfold coeff
  rw [L.comp (L.indexAt x) i j x (L.mem_domain x) hi hj]
  ring

/-- On a frame domain, the coefficient and the stored value vanish together. -/
theorem coeff_eq_zero_iff (s : M → ℂ) (hi : x ∈ L.domain i) :
    L.coeff s i x = 0 ↔ s x = 0 := by
  simp [coeff, L.factor_ne_zero (L.mem_domain x) hi]

/-- Holomorphic sections in the preferred frames. -/
@[expose] def sections : Submodule ℂ (M → ℂ) where
  carrier := {s | ∀ i, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (L.coeff s i) (L.domain i)}
  add_mem' := by
    intro s t hs ht
    change ∀ i, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (L.coeff (s + t) i) (L.domain i)
    intro i
    have he : L.coeff (s + t) i = L.coeff s i + L.coeff t i := by
      funext x
      simp [coeff, Pi.add_apply, mul_add]
    rw [he]
    exact (hs i).add (ht i)
  zero_mem' := by
    change ∀ i, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (L.coeff 0 i) (L.domain i)
    intro i
    have he : L.coeff 0 i = 0 := by funext x; simp [coeff]
    rw [he]
    exact contMDiffOn_const
  smul_mem' := by
    intro c s hs
    change ∀ i, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (L.coeff (c • s) i) (L.domain i)
    intro i
    have he : L.coeff (c • s) i = fun x ↦ c * L.coeff s i x := by
      funext x
      simp [coeff, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    rw [he]
    exact contMDiffOn_const.mul (hs i)

/-- A section is characterized by holomorphic coefficients on all frame domains. -/
theorem mem_sections_iff {s : M → ℂ} :
    s ∈ L.sections ↔ ∀ i, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (L.coeff s i) (L.domain i) := by
  rfl

/-- It suffices to check one fixed frame near each point. -/
theorem mem_sections_iff_at_index {s : M → ℂ} :
    s ∈ L.sections ↔ ∀ x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (L.coeff s (L.indexAt x)) x := by
  constructor
  · intro h x
    exact ((mem_sections_iff L).mp h (L.indexAt x) x (L.mem_domain x)).contMDiffAt
      ((L.domain (L.indexAt x)).isOpen.mem_nhds (L.mem_domain x))
  · intro h i x hx
    have hx' := L.mem_domain x
    have ht := (L.regular (L.indexAt x) i x ⟨hx', hx⟩).contMDiffAt
      (((L.domain (L.indexAt x)).isOpen.inter (L.domain i).isOpen).mem_nhds ⟨hx', hx⟩)
    apply ContMDiffAt.contMDiffWithinAt
    apply (ht.mul (h x)).congr_of_eventuallyEq
    filter_upwards [((L.domain (L.indexAt x)).isOpen.inter (L.domain i).isOpen).mem_nhds ⟨hx', hx⟩] with y hy
    exact L.coeff_change s hy.1 hy.2

theorem mem_trivial_sections_iff {s : M → ℂ} :
    s ∈ (trivial E M).sections ↔ ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ s := by
  rw [mem_sections_iff]
  change (∀ i : Unit, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun x ↦ 1 * s x) Set.univ) ↔ _
  simp [contMDiffOn_univ]

end LineCocycle

end ComplexGeometry
