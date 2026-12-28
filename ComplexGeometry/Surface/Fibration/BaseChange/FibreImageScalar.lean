module

public import ComplexGeometry.Surface.Fibration.BaseChange.FibreImageParameter
public import ComplexGeometry.Surface.Fibration.BaseChange.FibreSecondQuotient

/-!
# Local multiplication on the first and second direct images
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  {D : Opens B} (i : D ≤ (CurveDivisor.line (CurveDivisor.point b)).domain b)

open holomorphicGerms
open scoped moduleStalk

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [PreconnectedSpace X]
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z})) (d : Module.finrank ℂ E = 2)

include hpr hc d

theorem injective_smul_fibreParameter_first (hb : b ∈ D) :
    Injective (fun v : moduleStalk (holomorphicFirstDirectImage hp) b ↦
      ofOpen ℂ hb (fibreParameter b i) • v) := by
  obtain ⟨σ,hσ,he⟩ := exists_bijective_fibreIdealStalkMap hp b i hb 1
  intro v w h
  exact hσ.1 (injective_fibreIdealFirstMap hp b hpr hc d b ((he v).trans (h.trans (he w).symm)))

theorem surjective_smul_fibreParameter_second (hb : b ∈ D) :
    Surjective (fun v : moduleStalk (holomorphicHigherDirectImage hp 2) b ↦
      ofOpen ℂ hb (fibreParameter b i) • v) := by
  obtain ⟨σ,hσ,he⟩ := exists_bijective_fibreIdealStalkMap hp b i hb 2
  intro w
  obtain ⟨z,hz⟩ := surjective_fibreIdealSecondMap hp b hpr hc d b w
  obtain ⟨v,rfl⟩ := hσ.2 z
  exact ⟨v,(he v).symm.trans hz⟩

end ComplexGeometry
