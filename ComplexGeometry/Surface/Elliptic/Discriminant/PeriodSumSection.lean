module

import ComplexGeometry.Surface.Elliptic.Discriminant.VerticalLatticeSum
import ComplexGeometry.LineBundle.Section.BoundedCoefficients
import ComplexGeometry.Fibration.RegularValue.CodiscreteRegular
public import ComplexGeometry.Analysis.Lattice.Sum.InversePowers
public import ComplexGeometry.Surface.Elliptic.Flow.VerticalFlow

/-!
# Global sections of negative powers of the first direct image
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (hU : IsPrimitiveCorrection hp hs U) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  [T2Space X] {F : κ → ℂ → X → X}
  (hF : ∀ i, IsEntireFiberFlow p (verticalField hp hs R U hU e i)
    (verticalFlowDomain hp R e i) (F i))
  (hc : ∀ c, IsConnected (p ⁻¹' {c})) {k : ℕ} (hk : 2 < k)

include hF hk hc

/-- The prescribed coefficient is an inverse power sum on each regular
fiber. At a singular value the theorem gives the unique holomorphic
extension, with no lattice prescribed at that value. -/
theorem existsUnique_periodSumSection :
    ∃! s : (R.power (-(k : ℤ))).sections, ∀ i, ∀ b ∈ verticalFlowDomain hp R e i,
      (R.power (-(k : ℤ))).coeff s.val i b = latticeSum (timePeriods p (F i) b) k := by
  let S : Set B := regularValueOpen e hp hp.continuous.isProperMap
  have hS : S ∈ codiscrete B := eventually_regularValue_curve hp hp.continuous.isClosedMap
  let T := R.power (-(k : ℤ))
  let g := fun i b ↦ latticeSum (timePeriods p (F i) b) k
  have hh := T.existsUnique_section_of_bounded_coefficients hS g
    (fun i b hi hb ↦ contMDiffAt_vertical_latticeSum hp hs R U hU e hF hc hk (i := i) ⟨hi,hb⟩)
    (fun i _ hi ↦ exists_vertical_latticeSum_bound hp hs R U hU e hF hk (i := i) hi)
    (fun i j b hi hj hb ↦ vertical_latticeSum_change hp hs R U hU e hF
      (i := i) (j := j) ⟨hi,hb⟩ ⟨hj,hb⟩ k)
  obtain ⟨s,h,hu⟩ := hh
  exact ⟨s,fun i b hb ↦ h i b hb.1 hb.2,
    fun u h' ↦ hu u (fun i b hi hb ↦ h' i b ⟨hi,hb⟩)⟩

theorem exists_periodSumSection :
    ∃ s : (R.power (-(k : ℤ))).sections,
      ∀ i, ∀ b ∈ verticalFlowDomain hp R e i,
        s.val b = latticeSum (timePeriods p (F (R.indexAt b)) b) k ∧
        (R.power (-(k : ℤ))).coeff s.val i b = latticeSum (timePeriods p (F i) b) k := by
  obtain ⟨s,h,_⟩ := existsUnique_periodSumSection hp hs R U hU e hF hc hk
  refine ⟨s,fun i b hb ↦ ⟨?_,h i b hb⟩⟩
  exact ((R.power (-(k : ℤ))).coeff_indexAt s.val b).symm.trans
    (h (R.indexAt b) b ⟨R.mem_domain b,hb.2⟩)

end ComplexGeometry
