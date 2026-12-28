module

public import ComplexGeometry.LineBundle.Sheaf.Module
public import ComplexGeometry.LineBundle.Section.Restriction

/-!
# Local trivializations of line bundles on the given cover

The local frame has coordinate one in its own chart. Its stored value in
the frame of a point is the corresponding transition factor.
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  (L : LineCocycle E M ι)
  {i : ι} {U V : Opens M}

/-- Use the `i`th frame on any open contained in its domain. -/
def localFrame (h : U ≤ L.domain i) : L.sectionsOn U :=
  ⟨fun x ↦ L.factor i (L.indexAt x.val) x.val, by
    apply (L.restrict U).mem_sections_iff_at_index.mpr
    intro x
    let j := L.indexAt x.val
    have hxj : x.val ∈ L.domain j := L.mem_domain x.val
    have hxi : x.val ∈ L.domain i := h x.property
    have hr := (L.regular i j x.val ⟨hxi, hxj⟩).contMDiffAt
      (((L.domain i).isOpen.inter (L.domain j).isOpen).mem_nhds ⟨hxi, hxj⟩)
    apply (hr.comp x (contMDiff_subtypeVal (U := U)).contMDiffAt).congr_of_eventuallyEq
    filter_upwards [((L.domain j).isOpen.preimage continuous_subtypeVal).mem_nhds hxj] with y hy
    change L.factor (L.indexAt y.val) j y.val * L.factor i (L.indexAt y.val) y.val = L.factor i j y.val
    exact (L.comp i (L.indexAt y.val) j y.val (h y.property) (L.mem_domain y.val) hy).symm
  ⟩

@[simp]
theorem localFrame_apply (h : U ≤ L.domain i) (x : U) :
    (L.localFrame h).val x = L.factor i (L.indexAt x.val) x.val := by
  rfl

theorem localFrame_ne_zero (h : U ≤ L.domain i) (x : U) : (L.localFrame h).val x ≠ 0 := by
  exact L.factor_ne_zero (h x.property) (L.mem_domain x.val)

theorem localFrame_change {j : ι} (hi : U ≤ L.domain i) (hj : U ≤ L.domain j) (x : U) :
    (L.localFrame hi).val x = L.factor i j x.val * (L.localFrame hj).val x := by
  simpa [localFrame_apply, mul_comm] using L.comp i j (L.indexAt x.val) x.val (hi x.property) (hj x.property) (L.mem_domain x.val)

theorem restrictSections_localFrame (h : U ≤ V) (hi : V ≤ L.domain i) :
    L.restrictSections h (L.localFrame hi) = L.localFrame (h.trans hi) := by
  apply Subtype.ext
  rfl

theorem restrictSections_smul (h : U ≤ V) (g : HolomorphicFunction E V) (s : L.sectionsOn V) :
    L.restrictSections h (g • s) = holomorphicRestrict h g • L.restrictSections h s := by
  apply Subtype.ext
  rfl

/-- Recover the coefficient in a chosen frame over `U`. -/
def localCoeffEquiv (h : U ≤ L.domain i) :
    L.sectionsOn U ≃ₗ[HolomorphicFunction E U] HolomorphicFunction E U :=
  ((L.restrict U).frameEquiv (L.localFrame h) (L.localFrame_ne_zero h)).symm

theorem localCoeffEquiv_apply (h : U ≤ L.domain i) (s : L.sectionsOn U) (x : U) :
    L.localCoeffEquiv h s x = L.factor (L.indexAt x.val) i x.val * s.val x := by
  change s.val x / L.factor i (L.indexAt x.val) x.val = _
  rw [div_eq_mul_inv, L.factor_inv (h x.property) (L.mem_domain x.val)]
  ring

theorem localCoeffEquiv_toOpen (h : U ≤ L.domain i) (s : L.sections) (x : U) :
    L.localCoeffEquiv h (L.toOpen U s) x = L.coeff s.val i x.val := by
  rw [localCoeffEquiv_apply]
  rfl

theorem localCoeffEquiv_restrict (h : U ≤ V) (hi : V ≤ L.domain i) (s : L.sectionsOn V) :
    L.localCoeffEquiv (h.trans hi) (L.restrictSections h s) =
      holomorphicRestrict h (L.localCoeffEquiv hi s) := by
  ext x
  rw [localCoeffEquiv_apply, holomorphicRestrict_apply, localCoeffEquiv_apply]
  rfl

end ComplexGeometry.LineCocycle
