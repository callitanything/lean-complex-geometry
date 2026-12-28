module

public import ComplexGeometry.Surface.Fibration.BaseChange.FibreLineEquation
public import ComplexGeometry.Sheaf.Fibre.DirectImage.FibreImageCohomology
public import ComplexGeometry.Divisor.LineBundle.InvertibleDivisorModule

/-!
# Restriction of a higher image stalk to a full Cartier fibre
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits LineCocycle

variable {E X B : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B) (K : LineCocycle E X ι)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

local notation "s" => fibreDivisorSection hp b

theorem subsingleton_fibreLine_off (x : X) (hx : p x ≠ b) :
    Subsingleton (moduleStalk (divisorModule s K) x) :=
  (isDivisorLine_divisorModule K s).subsingleton (mt (fibreDivisorSection_zero_iff hp b x).mp hx)

/-- Restriction to the fibre with all its multiplicities, induced by the quotient map. -/
def fibreLineRestriction (q : ℕ) :
    moduleStalk (higherDirectImage hp K.moduleSheaf q) b →ₗ[ℂ]
      moduleCohomology (divisorModule s K) q :=
  (imageGermEquivOfFibre hp (subsingleton_fibreLine_off hp b K) q).symm.toLinearMap.comp
    (moduleStalkMap b (higherDirectImageMap hp q (divisorProjection s K)))

variable (hd : Dense {x | (fibreDivisorSection hp b).val x ≠ 0})

include hd in
theorem exact_fibreLineRestriction (q : ℕ) :
    Function.Exact (moduleStalkMap b (higherDirectImageMap hp q (contractSection s K).moduleMap))
      (fibreLineRestriction hp b K q) := by
  apply LinearEquiv.postcomp_exact_iff_exact.mpr
  exact higherDirectImageMap_exact hp (shortExact_divisorSequence K hd) q b

open holomorphicGerms
open scoped moduleStalk

include hd in
/-- The kernel consists precisely of the multiples of the germ of a local parameter. -/
theorem fibreLineRestriction_eq_zero_iff {D : Opens B}
    (i : D ≤ (CurveDivisor.line (CurveDivisor.point b)).domain b) (hb : b ∈ D)
    (q : ℕ) (v : moduleStalk (higherDirectImage hp K.moduleSheaf q) b) :
    fibreLineRestriction hp b K q v = 0 ↔
      ∃ w : moduleStalk (higherDirectImage hp K.moduleSheaf q) b,
        ofOpen ℂ hb (fibreParameter b i) • w = v := by
  obtain ⟨σ,hσ,he⟩ := exists_bijective_fibreLineStalkMap hp b K i hb q
  rw [exact_fibreLineRestriction hp b K hd q v]
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨w,rfl⟩ := hσ.2 z
    exact ⟨w,(he w).symm⟩
  · rintro ⟨w,rfl⟩
    exact ⟨σ w,he w⟩

end ComplexGeometry
