module

import ComplexGeometry.Divisor.Residual.ResidualInclusion
public import ComplexGeometry.Curve.Chart.SingleParameter
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
public import ComplexGeometry.Divisor.Residual.ResidualSection
import ComplexGeometry.Manifold.Canonical.Section.PowerRestriction

/-!
# Multiplicity along a whole fiber

A local witness consists of a power of the pulled back curve
parameter times a section supported over the center and having no
further whole fiber factor.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {t : HolomorphicFunction ℂ B} {b : B}
  {r : ℕ}

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem dense_parameter_on_tube (ho : IsOpenMap p) {U : Opens B}
    {b : U} {t : HolomorphicFunction ℂ U} (ht : IsSingleParameter t b) :
    Dense {x | holomorphicPullback (contMDiff_tubeProjection hp U) t x ≠ 0} := by
  have hq : IsOpenMap (tubeProjection hp.continuous U) := by
    exact (ho.comp (fiberTube hp.continuous U).isOpen.isOpenMap_subtypeVal).subtype_mk _
  exact ht.dense.preimage hq

/-- Order along the entire fiber, computed on some neighborhood of the center. -/
def HasVerticalOrderAt (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (u : L.sections)
    (b : B) (r : ℕ) : Prop :=
  ∃ (U : Opens B) (hb : b ∈ U), (U : Set B) ⊆ (chartAt ℂ b).source ∧
    ∃ (t : HolomorphicFunction ℂ U), IsSingleParameter t ⟨b, hb⟩ ∧
      (∀ z : U, t z = curveParameter b z.val) ∧
      ∃ w : L.sectionsOn (fiberTube hp.continuous U),
        L.toOpen (fiberTube hp.continuous U) u =
          (holomorphicPullback (contMDiff_tubeProjection hp U) t ^ r) • w ∧
        IsResidual (holomorphicPullback (contMDiff_tubeProjection hp U) t) w

variable {hp} in
theorem HasVerticalOrderAt.exists_on (h : HasVerticalOrderAt hp u b r)
    (ho : IsOpenMap p) {W : Opens B} (hbW : b ∈ W) :
    ∃ (U : Opens B) (hb : b ∈ U), U ≤ W ∧
      ∃ (t : HolomorphicFunction ℂ U), IsSingleParameter t ⟨b, hb⟩ ∧
        (∀ z : U, t z = curveParameter b z.val) ∧
        ∃ w : L.sectionsOn (fiberTube hp.continuous U),
          L.toOpen (fiberTube hp.continuous U) u =
            (holomorphicPullback (contMDiff_tubeProjection hp U) t ^ r) • w ∧
          IsResidual (holomorphicPullback (contMDiff_tubeProjection hp U) t) w := by
  obtain ⟨U, hbU, hchart, t, ht, htval, w, hw, hres⟩ := h
  let V : Opens B := U ⊓ W
  have hbV : b ∈ V := ⟨hbU, hbW⟩
  have hVU : V ≤ U := inf_le_left
  have hVW : V ≤ W := inf_le_right
  obtain ⟨t', ht', htval'⟩ := exists_singleParameter_on hbV (by
    intro x hx
    exact hchart (hVU hx))
  let A := fiberTube hp.continuous U
  let C := fiberTube hp.continuous V
  have i : C ≤ A := fun x hx ↦ hVU hx
  have he : holomorphicPullback (contMDiff_tubeProjection hp V) t' =
      holomorphicPullback (contMDiff_inclusion i)
        (holomorphicPullback (contMDiff_tubeProjection hp U) t) := by
    ext x
    change t' ⟨p x.val, x.property⟩ = t ⟨p x.val, i x.property⟩
    rw [htval', htval]
  have hi : ∀ x : A, holomorphicPullback (contMDiff_tubeProjection hp U) t x = 0 →
      x.val ∈ C := by
    intro x hx
    have hz := (ht.eq_zero_iff (tubeProjection hp.continuous U x)).mp hx
    change p x.val ∈ V
    have hz' : p x.val = b := congrArg Subtype.val hz
    rw [hz']
    exact hbV
  have hres' := hres.restrictSections (dense_parameter_on_tube hp ho ht) i hi
  refine ⟨V, hbV, hVW, t', ht', htval', L.restrictSections i w, ?_, ?_⟩
  · apply Subtype.ext
    funext x
    have hh := congrFun (congrArg Subtype.val hw) ⟨x.val, i x.property⟩
    simpa [sections_smul_apply, he] using hh
  · rw [he]
    exact hres'

end ComplexGeometry.LineCocycle
