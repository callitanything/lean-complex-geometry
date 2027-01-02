module

public import ComplexGeometry.Surface.Intersection.Equation.WedgeForm
import ComplexGeometry.Surface.Anticanonical.QuarticExpansion
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Section.Differential.Bracket
public import ComplexGeometry.LineBundle.Section.Jacobian.Section
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
import ComplexGeometry.Divisor.DefiningSection.Transport
import ComplexGeometry.LineBundle.Section.Jacobian.CriticalBracket
import ComplexGeometry.LineBundle.Section.Jacobian.CubicRatio
import ComplexGeometry.LineBundle.Section.Jacobian.RatioChart
import ComplexGeometry.Surface.Anticanonical.CriticalParameters
import ComplexGeometry.Surface.Intersection.Equation.PairDifferential
import ComplexGeometry.Surface.Intersection.Equation.WedgeSquare

/-!
# The two derivatives of the pencil ratio in coordinates at a critical point
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
variable {a : M} {u : (H.power 2).sections} {x : M}
variable {v : (H.power 3).sections}
variable (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s)
    (ha : commonZeros s t = {a}) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) (i : (H.weightedJacobianLine 2).Iso (H.power 3))
    (he : v = i.sectionsEquiv (weightedJacobian k s t u))

variable (hx : s.val x ≠ 0) (hz : sectionBracket s t x = 0)
variable (e : E ≃L[ℂ] ℂ × ℂ)

include hu hp hs hn ha hv he hx hz e in
theorem hasWedgeForm_critical_ratio :
    HasWedgeForm k (fun y ↦ t.val y / s.val y) x
      (localIntersection v (weightedJacobian k s t v) x) := by
  let f := (fun y ↦ t.val y / s.val y)
  let z := (fun y ↦ u.val y / s.val y ^ 2 - u.val x / s.val x ^ 2)
  let w := (fun y ↦ v.val y / s.val y ^ 3)
  let S := H.coeff s.val (H.indexAt x)
  have hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x := H.contMDiffAt_div t s hx
  have hh : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ u.val y / s.val y ^ 2) x :=
    (H.power 2).contMDiffAt_div u (H.powSection s 2) (pow_ne_zero 2 hx)
  have hw : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ v.val y / s.val y ^ 3) x :=
    (H.power 3).contMDiffAt_div v (H.powSection s 3) (pow_ne_zero 3 hx)
  have hR := weightedJacobian_zero_of_bracket s t k u (Or.inl hx) hz
  have hv₀ : v.val x = 0 := by rw [he,i.sectionsEquiv_zero_iff]; exact hR
  obtain ⟨g,A,hg,hg₀,hm,hA,h₁⟩ := exists_quartic_expansion hu hp hs hn ha hv k i he hx hz e
  obtain ⟨c,hc,hc₀,h₂⟩ := exists_cubic_ratio_unit k s t i he hx
  have hq := isLocalDiffeomorphAt_of_injective_pair e
    (hh.sub (contMDiffAt_const (c := u.val x / s.val x ^ 2))) hw
    (injective_square_cubic_critical hu hp hn ha hv k i he hx hz)
  have hS : ContinuousAt S x := (H.mem_sections_iff_at_index.mp s.property x).continuousAt
  have hS₀ : S x ≠ 0 := by rw [show S x = s.val x from H.coeff_indexAt _ _]; exact hx
  have hB := (hS.pow 5).inv₀ (pow_ne_zero 5 hS₀)
  refine ⟨hf,z,w,g,(fun y ↦ (S y ^ 5)⁻¹ * A y),(fun y ↦ (S y ^ 5)⁻¹),
    (fun y ↦ (c y)⁻¹),hq,sub_self _,?_,hg,hg₀,hm,hB.mul hA.continuousAt,hB,
    hc.continuousAt.inv₀ hc₀,inv_ne_zero (pow_ne_zero 5 hS₀),inv_ne_zero hc₀,?_⟩
  · simp only [w,hv₀,zero_div]
  have h₃ : chartWedge k f z x =ᶠ[𝓝 x] chartWedge k f (fun y ↦ u.val y / s.val y ^ 2) x := by
    simpa only [sub_zero] using chartWedge_sub_const k hf hh 0 (u.val x / s.val x ^ 2)
  filter_upwards [h₁,h₂,h₃,weightedJacobian_coeff_ratio k s t v hx,
    hS.eventually_ne hS₀,hc.continuousAt.eventually_ne hc₀] with y h₁ h₂ h₃ h₄ hS hc
  constructor
  · have ht : S y ^ 5 * chartWedge k f w x y = g (z y) + A y * w y :=
      h₄.symm.trans h₁
    rw [mul_assoc,← mul_add,← ht,inv_mul_cancel_left₀ (pow_ne_zero 5 hS)]
  · change chartWedge k f z x y = (c y)⁻¹ * (v.val y / s.val y ^ 3)
    rw [h₃,h₂,inv_mul_cancel_left₀ hc]

end ComplexGeometry.LineCocycle
