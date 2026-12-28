module

public import ComplexGeometry.LineBundle.Morphism.Iso
public import ComplexGeometry.LineBundle.Root.Action

/-!
# Transport of roots through a line bundle isomorphism

The isomorphism can change frames by a variable multiplier. Require that
its nth power takes the specified frame precisely to the other one.
-/

@[expose] public noncomputable section

open Bundle Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle.Root

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}

variable {κ : Type*} {K : LineCocycle E M κ}
  {t : (K.power n).sections} {ht : ∀ x, t.val x ≠ 0}
  (e : L.Iso K) (h : ∀ x, e.hom.val x ^ n * s.val x = t.val x)

/-- Map a root by the specified fibrewise multiplier. -/
def change (h : ∀ x, e.hom.val x ^ n * s.val x = t.val x)
    (r : L.Root s hn hs) : K.Root t hn ht :=
  ⟨r.base, e.hom.val r.base * r.value, by
      rw [mul_pow, r.equation, h r.base]
  ⟩

@[simp]
theorem base_change (r : L.Root s hn hs) : (change (ht := ht) e h r).base = r.base := by
  rfl

@[simp]
theorem value_change (r : L.Root s hn hs) :
    (change (ht := ht) e h r).value = e.hom.val r.base * r.value := by
  rfl

theorem coord_change (r : L.Root s hn hs) {i : ι} {j : κ}
    (hi : r.base ∈ L.domain i) (_hj : r.base ∈ K.domain j) :
    coord j (change (ht := ht) e h r) =
      (L.homLine K).coeff e.hom.val (i, j) r.base * coord i r := by
  rw [L.homLine_coeff K]
  simp only [coord, base_change, value_change, coeff]
  have hn := L.factor_ne_zero (L.mem_domain r.base) hi
  field_simp

theorem continuous_change :
    Continuous (change (hn := hn) (hs := hs) (ht := ht) e h) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  let i := L.indexAt r.base
  let j := K.indexAt r.base
  have hi : r.base ∈ L.domain i := L.mem_domain r.base
  have hj : r.base ∈ K.domain j := K.mem_domain r.base
  apply (continuousAt_iff (i := j) (by simpa [Root.change] using hj)).mpr
  constructor
  · exact continuous_base.continuousAt
  · have hc := (((L.homLine K).mem_sections_iff.mp e.hom.property) (i, j)).continuousOn.continuousAt
      (((L.homLine K).domain (i, j)).isOpen.mem_nhds ⟨hi, hj⟩)
    have hp := continuous_base.continuousAt (x := r)
    apply ((hc.comp hp).mul (continuousAt_coord hi)).congr_of_eventuallyEq
    filter_upwards [hp.preimage_mem_nhds ((L.domain i).isOpen.mem_nhds hi),
      hp.preimage_mem_nhds ((K.domain j).isOpen.mem_nhds hj)] with q hqi hqj
    exact coord_change e h q hqi hqj

include h in
theorem change_reverse (x : M) : e.symm.hom.val x ^ n * t.val x = s.val x := by
  rw [← h x, Iso.symm_hom_apply, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (e.ne_zero x)), one_mul]

/-- An equivariant homeomorphism over the base. -/
def changeHomeomorph : L.Root s hn hs ≃ₜ K.Root t hn ht where
  toFun := change e h
  invFun := change e.symm (change_reverse e h)
  left_inv := by
    intro r
    apply Root.ext <;> simp [Root.change, e.ne_zero]
  right_inv := by
    intro r
    apply Root.ext <;> simp [Root.change, e.ne_zero]
  continuous_toFun := continuous_change e h
  continuous_invFun := continuous_change e.symm (change_reverse e h)

theorem changeHomeomorph_smul (ζ : rootsOfUnity n ℂ) (r : L.Root s hn hs) :
    changeHomeomorph (ht := ht) e h (ζ • r) =
      ζ • changeHomeomorph (ht := ht) e h r := by
  apply Root.ext
  · rfl
  · change e.hom.val r.base * ((ζ.val : ℂ) * r.value) = (ζ.val : ℂ) * (e.hom.val r.base * r.value)
    ring

end ComplexGeometry.LineCocycle.Root
