module

import ComplexGeometry.Curve.LinearSeries.Wronskian
import ComplexGeometry.Curve.Degree.SimpleZerosDegree
import ComplexGeometry.Curve.Point.TensorDivision
public import ComplexGeometry.Curve.Point.Section
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet
import ComplexGeometry.LineBundle.Section.Differential.ProductDifferential

/-!
# Evaluation of the Wronskian quotient at the two points
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

namespace LineCocycle

variable {B : Type} {ι κ : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {L : LineCocycle ℂ B ι} {K : LineCocycle ℂ B κ} {b c : B} {s t : L.sections}
  (hs : IsPointSection s b) (ht : IsPointSection t c)
  (hne : b ≠ c) (w : (canonicalLine ℂ B).Hom K)
  (hb : w.val b = 0) (hc : w.val c = 0)

include hs ht hne hb hc in
/-- Divide the image of the Wronskian by both point sections. Its two
values are the derivatives of the line map with opposite signs. -/
theorem exists_wronskian_quotient [ConnectedSpace B] :
    ∃ u : K.sections, u.val b = sectionDifferential w b 1 ∧
      u.val c = -sectionDifferential w c 1 := by
  let r := ((w.tensorLeft L).tensorLeft L).mapSections (wronskian s t)
  have hr (x : B) (h : w.val x = 0) : r.val x = 0 := by
    change w.val x * (wronskian s t).val x = 0
    rw [h,zero_mul]
  obtain ⟨u,hu⟩ := hs.exists_two_point_quotient ht hne (hr b hb) (hr c hc)
  have he (x : B) := congrArg
    (fun f : (L.tensor (L.tensor K)).sections ↦ sectionDifferential f x 1) hu
  have hd (x : B) (hx : w.val x = 0) :
      s.val x * (t.val x * sectionDifferential u x 1 + u.val x * sectionDifferential t x 1) +
        t.val x * u.val x * sectionDifferential s x 1 =
        (t.val x * sectionDifferential s x 1 - s.val x * sectionDifferential t x 1) *
          sectionDifferential w x 1 := by
    have h := he x
    dsimp only [r] at h
    rw [sectionDifferential_tensorSections,sectionDifferential_tensorSections,
      sectionDifferential_mapSections,Hom.tensorLeft_apply,Hom.tensorLeft_apply,hx,
      zero_mul,zero_add,sectionDifferential_tensorLeft,sectionDifferential_tensorLeft,
      wronskian_apply] at h
    exact h
  refine ⟨u,?_,?_⟩
  · have h := hd b hb
    rw [hs.at_point,zero_mul,zero_add,zero_mul,sub_zero] at h
    apply mul_left_cancel₀ (mul_ne_zero (ht.away b hne) hs.differential_ne_zero)
    linear_combination h
  · have h := hd c hc
    rw [ht.at_point,zero_mul,zero_add,zero_mul,zero_mul,add_zero,zero_sub] at h
    apply mul_left_cancel₀ (mul_ne_zero (hs.away c hne.symm) ht.differential_ne_zero)
    linear_combination h

end LineCocycle

end ComplexGeometry
