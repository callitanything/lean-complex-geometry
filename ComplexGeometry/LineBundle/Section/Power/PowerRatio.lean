module

public import ComplexGeometry.LineBundle.Section.Ratio
import ComplexGeometry.LineBundle.Section.PowerCancellation
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology

/-!
# Comparing two roots of sections

Identify the two root lines by some isomorphism. Its power can differ
from the prescribed identification by an arbitrary holomorphic unit.
This unit must be retained on a noncompact space.
-/

public section

open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}

variable {ν : Type*} {N : LineCocycle E M ν}
  {n : ℕ} {s : L.sections} {t : K.sections} {u v : N.sections}
  {e : (L.power n).Iso N} {f : (K.power n).Iso N}

/-- Keep track of the unit arising from the two power identifications. -/
theorem exists_ratio_unit_of_iso (d : L.Iso K)
    (he : e.sectionsEquiv (L.powSection s n) = u)
    (hf : f.sectionsEquiv (K.powSection t n) = v) :
    ∃ c : HolomorphicFunction E M, (∀ x, c x ≠ 0) ∧
      ∀ x, ((d.sectionsEquiv s).val x / t.val x) ^ n = c x * (u.val x / v.val x) := by
  let q := (d.power n).trans f
  let c : HolomorphicFunction E M := ⟨fun x ↦ q.hom.val x / e.hom.val x, q.contMDiff_div e⟩
  refine ⟨c, fun x ↦ div_ne_zero (q.ne_zero x) (e.ne_zero x), ?_⟩
  intro x
  have hu := congrFun (congrArg Subtype.val he) x
  have hv := congrFun (congrArg Subtype.val hf) x
  simp only [Iso.sectionsEquiv_apply, powSection_apply] at hu hv
  change ((d.sectionsEquiv s).val x / t.val x) ^ n =
    (q.hom.val x / e.hom.val x) * (u.val x / v.val x)
  rw [← hu, ← hv]
  change ((d.sectionsEquiv s).val x / t.val x) ^ n =
    (((d.power n).trans f).hom.val x / e.hom.val x) *
      ((e.hom.val x * s.val x ^ n) / (f.hom.val x * t.val x ^ n))
  rw [Iso.trans_hom_apply]
  simp only [Iso.sectionsEquiv_apply, Iso.power, zpow_natCast, div_eq_mul_inv,
    mul_inv_rev, mul_pow]
  field_simp [e.ne_zero x, f.ne_zero x]
  simp [div_eq_mul_inv, inv_pow]

/-- The ratio of roots is holomorphic away from the second zero locus. -/
theorem exists_ratio_of_common_power [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [ConnectedSpace M]
    (hn : 0 < n) (hc : n.Coprime (Nat.card (FirstHomology M)))
    (he : e.sectionsEquiv (L.powSection s n) = u)
    (hf : f.sectionsEquiv (K.powSection t n) = v) :
    ∃ (g : M → ℂ) (c : HolomorphicFunction E M), (∀ x, c x ≠ 0) ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ g {x | v.val x ≠ 0} ∧
      ∀ x, g x ^ n = c x * (u.val x / v.val x) := by
  obtain ⟨d⟩ := nonempty_iso_of_power_of_coprime hn hc (e.trans f.symm)
  obtain ⟨c, hc', hratio⟩ := exists_ratio_unit_of_iso d he hf
  refine ⟨fun x ↦ (d.sectionsEquiv s).val x / t.val x, c, hc', ?_, hratio⟩
  apply K.contMDiffOn_div
  intro x hx ht
  have hv := congrFun (congrArg Subtype.val hf) x
  simp only [Iso.sectionsEquiv_apply, powSection_apply, ht, zero_pow hn.ne', mul_zero] at hv
  exact hx hv.symm

end ComplexGeometry.LineCocycle
