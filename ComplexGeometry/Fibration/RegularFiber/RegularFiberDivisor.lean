module

public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.AnalyticSet.Regular.SimpleEquation
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection

/-!
# The divisor of a regular fiber is a smooth hypersurface
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T1Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (b : B)

omit [T1Space B] in
theorem isDefiningSection_fiberDivisorSection
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) :
    IsDefiningSection (fiberDivisorSection hp b) (p ⁻¹' {b}) := by
  let K := CurveDivisor.line (CurveDivisor.point b)
  let t := CurveDivisor.canonicalSection (CurveDivisor.point b) (CurveDivisor.point_nonneg b)
  let j := K.indexAt b
  have hb : b ∈ K.domain j := K.mem_domain b
  have ht : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (K.coeff t.val j) b :=
    ((K.mem_sections_iff.mp t.property) j b hb).contMDiffAt ((K.domain j).isOpen.mem_nhds hb)
  have hzero : K.coeff t.val j b = 0 := by
    apply (K.coeff_eq_zero_iff t.val hb).mpr
    exact (CurveDivisor.isPointSection b).at_point
  have hord : curveOrderAt (K.coeff t.val j) b = 1 := (CurveDivisor.isPointSection b).simple
  have hsur := (curveOrderAt_eq_one_iff_surjective ht hzero).mp hord
  refine ⟨fun x ↦ fiberDivisorSection_zero_iff hp b x, ?_⟩
  intro x hx
  have hpx : p x = b := (fiberDivisorSection_zero_iff hp b x).mp hx
  have hdom : x ∈ (K.pullback hp).domain j := by
    change p x ∈ K.domain j
    simpa only [hpx] using hb
  apply (surjective_sectionDifferential_iff (fiberDivisorSection hp b) hx hdom).mpr
  change Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) ((K.coeff t.val j) ∘ p) x)
  rw [mfderiv_comp x (hpx.symm ▸ ht.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp))]
  rw [hpx]
  exact hsur.comp (hd x hpx)

end ComplexGeometry
