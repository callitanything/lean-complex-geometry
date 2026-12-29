module

public import ComplexGeometry.Surface.Fibration.BaseChange.FibreLineEuler
public import ComplexGeometry.Sheaf.Fibre.DirectImage.FibreUpperBound

/-!
# Invariance of the Euler characteristic on full Cartier fibres
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Module LineCocycle holomorphicGerms
open scoped moduleStalk

variable {E X B : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B) (K : LineCocycle E X ι)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (hd : Dense {x | (fibreDivisorSection hp b).val x ≠ 0})
  [T2Space X] (hpr : IsProperMap p)

local notation "s" => fibreDivisorSection hp b
local notation "R" => higherDirectImage hp K.moduleSheaf

include hpr in
theorem eventually_subsingleton_fibreLineCohomology :
    ∀ᶠ q in atTop, Subsingleton (moduleCohomology (divisorModule s K) q) :=
  eventually_subsingleton_cohomology_of_fibre hp hpr (isCoherent_divisorModule s K)
    (subsingleton_fibreLine_off hp b K)

include hd hpr in
theorem eventually_fibreLineEuler_eq_sum :
    ∀ᶠ n in atTop, moduleEulerChar (divisorModule s K) =
      ∑ q ∈ Finset.range n, (-1 : ℤ) ^ q * finrank (holomorphicGerms ℂ b) (moduleStalk (R q) b) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1
    (eventually_subsingleton_fibreLineCohomology hp b K hpr)
  exact (eventually_ge_atTop m).mono fun _ hn ↦
    fibreLineEuler_eq_sum hp b K hd hpr (fun q hq ↦ hm q (hn.trans hq))

include hd hpr in
/-- Only the two fibres under comparison have to be Cartier. The section
and the quotient retain their vanishing multiplicities. -/
theorem moduleEulerChar_fibreLine_eq [PreconnectedSpace B] (c : B)
    (hc : Dense {x | (fibreDivisorSection hp c).val x ≠ 0}) :
    moduleEulerChar (divisorModule s K) =
      moduleEulerChar (divisorModule (fibreDivisorSection hp c) K) := by
  obtain ⟨n,hb,hc'⟩ := ((eventually_fibreLineEuler_eq_sum hp b K hd hpr).and
    (eventually_fibreLineEuler_eq_sum hp c K hc hpr)).exists
  rw [hb,hc']
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [finrank_moduleStalk_eq_of_preconnected (K.isCoherent.higherDirectImage hp hpr q) b c]

end ComplexGeometry
