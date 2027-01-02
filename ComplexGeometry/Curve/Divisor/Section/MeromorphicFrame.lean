module

import ComplexGeometry.Curve.Germ.CurveMeromorphicOrder
public import ComplexGeometry.Curve.Divisor.DivisorLine
public import ComplexGeometry.LineBundle.Morphism.Iso
public import ComplexGeometry.Curve.Germ.CurvePole

/-!
# A meromorphic frame of a line on a curve

The scalar at each point is read in the preferred frame there.
Regularity and orders are tested in a fixed local frame near that point.
Values at isolated poles and removable singularities are immaterial.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CurveDivisor

variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T1Space B] {D : Function.locallyFinsupp B ℤ} {L : LineCocycle ℂ B ι} {s : B → ℂ}

/-- The preferred scalars of a meromorphic section of divisor `D`. -/
def HasMeromorphicDivisor (L : LineCocycle ℂ B ι) (s : B → ℂ)
    (D : Function.locallyFinsupp B ℤ) : Prop :=
  ∀ b, CurveMeromorphicAt (L.coeff s (L.indexAt b)) b ∧
    curveMeromorphicOrderAt (L.coeff s (L.indexAt b)) b = (D b : WithTop ℤ)

omit [T1Space B] in
theorem HasMeromorphicDivisor.in_frame (h : L.HasMeromorphicDivisor s D)
    {b : B} {i : ι} (hi : b ∈ L.domain i) :
    CurveMeromorphicAt (L.coeff s i) b ∧
      curveMeromorphicOrderAt (L.coeff s i) b = (D b : WithTop ℤ) := by
  obtain ⟨u, hu, hun, hue⟩ := curveMeromorphicOrderAt_eq_iff.mp (h b)
  let a := L.indexAt b
  have ha : b ∈ L.domain a := L.mem_domain b
  have hv : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (L.factor a i) b :=
    (L.regular a i b ⟨ha, hi⟩).contMDiffAt
      (((L.domain a).isOpen.inter (L.domain i).isOpen).mem_nhds ⟨ha, hi⟩)
  have hvn : L.factor a i b ≠ 0 := L.factor_ne_zero ha hi
  apply curveMeromorphicOrderAt_eq_iff.mpr
  refine ⟨fun x ↦ u x * L.factor a i x, hu.mul hv, mul_ne_zero hun hvn, ?_⟩
  have hnear : ∀ᶠ x in 𝓝[≠] b, x ∈ L.domain a ∧ x ∈ L.domain i :=
    (show ∀ᶠ x in 𝓝 b, x ∈ L.domain a ∧ x ∈ L.domain i from
      ((L.domain a).isOpen.inter (L.domain i).isOpen).mem_nhds ⟨ha, hi⟩).filter_mono nhdsWithin_le_nhds
  filter_upwards [hue, hnear] with x hx hxi
  rw [L.coeff_change s hxi.1 hxi.2, hx]
  ring

theorem Iso.hasMeromorphicDivisor (e : (line D).Iso L) :
    L.HasMeromorphicDivisor e.hom.val D := by
  intro b
  let a := L.indexAt b
  let u := (line D).homLine L |>.coeff e.hom.val (b, a)
  have hu : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ u b := by
    exact (((line D).homLine L).mem_sections_iff_at_index.mp e.hom.property b)
  have hun : u b ≠ 0 := by
    simpa only [u, homLine_coeff, a, coeff_indexAt, line, id_eq, CurveDivisor.factor, ↓reduceIte, div_one] using e.ne_zero b
  apply curveMeromorphicOrderAt_eq_iff.mpr
  refine ⟨u, hu, hun, ?_⟩
  have hd : ∀ᶠ x in 𝓝[≠] b, x ∈ CurveDivisor.domain D b :=
    (show ∀ᶠ x in 𝓝 b, x ∈ CurveDivisor.domain D b from
      (CurveDivisor.domain D b).isOpen.mem_nhds (CurveDivisor.mem_domain D b)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hd, self_mem_nhdsWithin] with x hx hxb
  have hn : equation D b x ≠ 0 := zpow_ne_zero _ ((curveParameter_eq_zero_iff hx.1).not.mpr hxb)
  have he := coeff_of_ne D (fun _ ↦ (1 : ℂ)) hx hxb
  change (line D).factor ((line D).indexAt x) b x * 1 = equation D b x * 1 at he
  simp only [mul_one] at he
  have he' : u x = L.coeff e.hom.val a x / equation D b x := by
    rw [show u x = L.coeff e.hom.val a x / (line D).factor ((line D).indexAt x) b x from homLine_coeff _ _ _ _ _ _]
    rw [he]
  rw [he', ← equation]
  field_simp
  rfl

end ComplexGeometry.LineCocycle
