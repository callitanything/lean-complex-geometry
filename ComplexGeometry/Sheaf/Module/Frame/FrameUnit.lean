module

public import ComplexGeometry.Sheaf.Module.Frame.FrameCoefficient

/-!
# Changing a frame by an invertible function
-/

public section

open CategoryTheory Opposite Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V : Opens X} {s : onOpen N U}

theorem IsFrame.smul_unit (hs : IsFrame N s)
    {f : HolomorphicFunction E U} (hf : IsUnit f) :
    IsFrame N (f • s) := by
  intro V i
  have hu : IsUnit (holomorphicRestrict i f) := hf.map (holomorphicRestrict i)
  have hh (g : HolomorphicFunction E V) :
      g • HolomorphicModule.restrict N i (f • s) = (g * holomorphicRestrict i f) • HolomorphicModule.restrict N i s := by
    rw [map_smulₛₗ, mul_smul]
  constructor
  · intro g k h
    apply (hu.mul_right_inj).mp
    apply (hs i).injective
    change g • HolomorphicModule.restrict N i (f • s) = k • HolomorphicModule.restrict N i (f • s) at h
    rw [hh, hh] at h
    simpa only [mul_comm] using h
  · intro t
    obtain ⟨g, hg⟩ := (hs i).surjective t
    change g • HolomorphicModule.restrict N i s = t at hg
    obtain ⟨u, huu⟩ := hu
    refine ⟨g * ↑u⁻¹, ?_⟩
    change (g * ↑u⁻¹) • HolomorphicModule.restrict N i (f • s) = t
    rw [hh, ← huu, mul_assoc, Units.inv_mul, mul_one, hg]

theorem IsFrame.of_coeff_ne_zero (hs : IsFrame N s) {t : onOpen N U}
    (hn : ∀ x : U, hs.coeff le_rfl t x ≠ 0) :
    IsFrame N t := by
  have hu : IsUnit (hs.coeff le_rfl t) := (isUnit_holomorphicFunction_iff _).mpr hn
  have h := hs.smul_unit hu
  have he : hs.coeff le_rfl t • s = t := by
    simpa only [restrict_self] using hs.coeff_smul_frame le_rfl t
  rwa [he] at h

end HolomorphicModule

end ComplexGeometry
