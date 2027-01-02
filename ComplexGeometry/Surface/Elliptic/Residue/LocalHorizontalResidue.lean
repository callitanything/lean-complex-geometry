module

import ComplexGeometry.LineBundle.Morphism.LocalLineFactor
public import ComplexGeometry.Surface.Residue.Horizontal.HorizontalTrace
public import ComplexGeometry.LineBundle.Sheaf.FrameCover

/-!
# Local factorization of the trace through the first direct image
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Opposite TauCeti.RiemannSurface
open CategoryTheory LineCocycle LineCocycle.IsDefiningSection

open Manifold Oka.Grauert.Locality Oka.Stein.Open

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {D : Set X} (hD : IsSmoothHorizontalCurve E p D)
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (e : E ≃ₗ[ℂ] ℂ × ℂ)

namespace IsSmoothHorizontalCurve

variable [T2Space X] [IsManifold 𝓘(ℂ) ∞ B] (hpr : IsProperMap p)
  (η : (canonicalLine E X).sections)

/-- A local factorization through the first higher direct image, with a
specified horizontal curve and a specified canonical section. -/
theorem existsUnique_local_residue (b : B)
    (C : HolomorphicModule.FrameCover (holomorphicFirstDirectImage hp) B)
    (hf : Surjective (moduleStalkMap b (hD.boundary hp)))
    (ht : Surjective (moduleStalkMap b (hD.trace hp e hpr η))) :
    ∃ W : Opens B, b ∈ W ∧ Epi ((resF W _).map (hD.boundary hp)) ∧
      ∃! ψ : Oka.Stein.Open.restrict W (holomorphicFirstDirectImage hp) ≅
          Oka.Stein.Open.restrict W (canonicalLine ℂ B).moduleSheaf,
        (resF W _).map (hD.boundary hp) ≫ ψ.hom = (resF W _).map (hD.trace hp e hpr η) := by
  obtain ⟨W,hw,_,he,h⟩ := OpenImage.existsUnique_local_factor (hD.boundary hp)
    (hD.trace hp e hpr η) (C.mem_domain b) (C.basis (C.indexAt b)) hf ht
    (fun y _ _ _ ↦ hD.trace_congr hp e hpr η y)
  exact ⟨W,hw,he,h⟩

end IsSmoothHorizontalCurve

end ComplexGeometry
