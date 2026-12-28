module

public import ComplexGeometry.Surface.Fibration.BaseChange.FibreHigherQuotient
public import ComplexGeometry.Sheaf.Module.Local.StalkNakayama
public import ComplexGeometry.LineBundle.Projection.PullbackFrameImage

/-!
# Vanishing above the fibre dimension for pullbacks from a curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  [PreconnectedSpace X] (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))
  (d : Module.finrank ℂ E = 2)

include hpr hc d

open holomorphicGerms
open scoped moduleStalk

theorem surjective_smul_fibreParameter_higher {D : Opens B}
    (i : D ≤ (CurveDivisor.line (CurveDivisor.point b)).domain b) (hb : b ∈ D)
    (q : ℕ) (hq : 2 ≤ q) :
    Surjective (fun v : moduleStalk (holomorphicHigherDirectImage hp q) b ↦
      ofOpen ℂ hb (fibreParameter b i) • v) := by
  obtain ⟨σ,hσ,he⟩ := exists_bijective_fibreIdealStalkMap hp b i hb q
  intro w
  obtain ⟨z,hz⟩ := surjective_fibreIdealMap hp b hpr hc d q hq b w
  obtain ⟨v,rfl⟩ := hσ.2 z
  exact ⟨v,(he v).symm.trans hz⟩

/-- Apply Nakayama at each point, in every degree above the fibre dimension. -/
theorem subsingleton_holomorphicHigherStalk (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (moduleStalk (holomorphicHigherDirectImage hp q) b) := by
  have hf := ((isCoherent_structureSheaf E X).higherDirectImage hp hpr q).isFiniteType
  let D := (CurveDivisor.line (CurveDivisor.point b)).domain b
  have hb : b ∈ D := CurveDivisor.mem_domain (CurveDivisor.point b) b
  exact subsingleton_moduleStalk_of_surjective_smul hf hb (fibreParameter b le_rfl)
    (fibreParameter_zero b le_rfl hb)
    (surjective_smul_fibreParameter_higher hp b hpr hc d le_rfl hb q hq)

theorem isZero_holomorphicHigherDirectImage (q : ℕ) (hq : 2 ≤ q) :
    IsZero (holomorphicHigherDirectImage hp q) :=
  isZero_of_subsingleton_moduleStalk fun y ↦ subsingleton_holomorphicHigherStalk hp y hpr hc d q hq

theorem LineCocycle.isZero_higherDirectImage_pullback_surface {ι : Type*} (L : LineCocycle ℂ B ι)
    (q : ℕ) (hq : 2 ≤ q) :
    IsZero (higherDirectImage hp (L.pullback hp).moduleSheaf q) :=
  isZero_of_subsingleton_moduleStalk fun y ↦
    L.subsingleton_pullbackImageStalk hp y q (subsingleton_holomorphicHigherStalk hp y hpr hc d q hq)

end ComplexGeometry
