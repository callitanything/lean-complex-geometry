module

public import ComplexGeometry.LineBundle.Tensor.Iso
public import ComplexGeometry.LineBundle.Section.Identity

/-!
# Ratios of two sections of a line

Ratios are scalar holomorphic functions on the open where the
denominator is nonzero. This also applies to two isomorphisms between
the same lines, viewed as sections of the same Hom line.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  (L : LineCocycle E M ι) {K : LineCocycle E M κ}

/-- A nonnegative tensor power of a section, allowing zeros. -/
def powSection (s : L.sections) (n : ℕ) : (L.power n).sections :=
  ⟨s.val ^ n, L.pow_mem_power s.property n⟩

@[simp] theorem powSection_apply (s : L.sections) (n : ℕ) (x : M) :
    (L.powSection s n).val x = s.val x ^ n := by
  rfl

theorem contMDiffAt_div (s t : L.sections) {x : M} (ht : t.val x ≠ 0) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun z ↦ s.val z / t.val z) x := by
  let i := L.indexAt x
  have hx : x ∈ L.domain i := L.mem_domain x
  have hsn := ((L.mem_sections_iff.mp s.property) i x hx).contMDiffAt
    ((L.domain i).isOpen.mem_nhds hx)
  have htn := ((L.mem_sections_iff.mp t.property) i x hx).contMDiffAt
    ((L.domain i).isOpen.mem_nhds hx)
  have ht' : L.coeff t.val i x ≠ 0 := by
    intro hz
    exact ht ((L.coeff_eq_zero_iff t.val hx).mp hz)
  apply (hsn.div₀ htn ht').congr_of_eventuallyEq
  filter_upwards [(L.domain i).isOpen.mem_nhds hx] with y hy
  have hf := L.factor_ne_zero (L.mem_domain y) hy
  change s.val y / t.val y = (L.factor (L.indexAt y) i y * s.val y) /
    (L.factor (L.indexAt y) i y * t.val y)
  exact (mul_div_mul_left _ _ hf).symm

theorem contMDiffOn_div (s t : L.sections) {U : Set M} (ht : ∀ x ∈ U, t.val x ≠ 0) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun z ↦ s.val z / t.val z) U := by
  intro x hx
  exact (L.contMDiffAt_div s t (ht x hx)).contMDiffWithinAt

variable {L}

theorem Iso.powSection (e : L.Iso K) (s : L.sections) (n : ℕ) :
    (e.power n).sectionsEquiv (L.powSection s n) = K.powSection (e.sectionsEquiv s) n := by
  apply Subtype.ext
  funext x
  simp [Iso.sectionsEquiv_apply, Iso.power, mul_pow]

theorem Iso.contMDiff_div (e f : L.Iso K) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun z ↦ e.hom.val z / f.hom.val z) := by
  exact (L.homLine K).contMDiff_div f.hom f.ne_zero e.hom

end ComplexGeometry.LineCocycle
