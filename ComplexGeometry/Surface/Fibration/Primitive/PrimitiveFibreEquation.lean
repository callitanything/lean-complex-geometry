module

public import ComplexGeometry.LineBundle.Section.Power.PowerSectionCoeff
public import ComplexGeometry.Surface.Elliptic.Period.FibreMultiplicity

/-!
# A base parameter as a unit times the geometric power of a primitive equation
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

open CurveDivisor

theorem exists_unit_primitiveFibreEquation {x : X} {b : B} (hx : p x = b) :
    ∃ a : X → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ a x ∧ a x ≠ 0 ∧
      curveParameter b ∘ p =ᶠ[𝓝 x] fun y ↦ a y *
        (primitiveFibreLine hp hs b).coeff (primitiveFibreSection hp hs b).val
          ((primitiveFibreLine hp hs b).indexAt x) y ^ fibreMultiplicity hp hs b := by
  obtain ⟨e,he⟩ := primitiveFibreLine_power hp hs b
  have hd : x ∈ ((line (point b)).pullback hp).domain b := by
    change p x ∈ (line (point b)).domain b
    rw [hx]
    exact (line (point b)).mem_domain b
  obtain ⟨a,ha,hn,ht⟩ := exists_unit_coeff_of_mapSections_powSection
    (primitiveFibreSection hp hs b) e.symm.hom ((primitiveFibreLine hp hs b).mem_domain x)
    hd (e.symm.ne_zero x) (show e.symm.hom.mapSections
      ((primitiveFibreLine hp hs b).powSection (primitiveFibreSection hp hs b)
        (fibreMultiplicity hp hs b)) = fibreDivisorSection hp b from
      (congrArg e.sectionsEquiv.symm he.symm).trans (e.sectionsEquiv.symm_apply_apply _))
  refine ⟨a,ha,hn,EventuallyEq.trans ?_ ht⟩
  filter_upwards [(((line (point b)).pullback hp).domain b).isOpen.mem_nhds hd] with y hy
  have hc := coeff_distinguished (point b) (point_nonneg b) (a := b) (x := p y) hy
  rw [show ((point b) b).toNat = 1 by simp [point,locallyFinsuppWithin.single_apply],
    pow_one] at hc
  exact hc.symm

end ComplexGeometry
