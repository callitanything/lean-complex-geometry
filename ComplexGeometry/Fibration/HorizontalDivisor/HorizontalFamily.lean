module

public import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalTubeDisc
public import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalCurve
import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalDisc
import Mathlib.Topology.Algebra.Module.PerfectSpace

/-!
# Arbitrarily many transverse discs on a fixed tube
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Metric Manifold

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

namespace HorizontalBox

variable (H : HorizontalBox E p b x)

variable [T2Space X] [T2Space B] [IsManifold 𝓘(ℂ) ∞ B]
  [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (U : Opens B) (hb : b ∈ U)

include e hb in
theorem exists_curve (hU : U ≤ H.baseOpen hp.continuous) (n : ℕ) :
    ∃ D : Set (fiberTube hp.continuous U), IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D ∧
      D ⊆ Subtype.val ⁻¹' H.patch ∧ H.discOn hp.continuous U (H.chart x).1 ⊆ D ∧
      ∃ f : Fin n → fiberTube hp.continuous U, Injective f ∧ ∀ r, p (f r).val = b ∧ f r ∈ D := by
  have hinf : H.parameters.Infinite := infinite_of_mem_nhds _ (closedBall_mem_nhds _ H.pos)
  let a := Set.Infinite.natEmbedding H.parameters hinf
  let w (r : Fin n) : ℂ := a r.val
  have hw (r : Fin n) : w r ∈ H.parameters := (a r.val).property
  let T := insert (H.chart x).1 (range w)
  have hT : T ⊆ H.parameters :=
    insert_subset H.center_mem (range_subset_iff.mpr hw)
  let : Finite T := ((finite_range w).insert _).to_subtype
  let A (v : T) := H.discOn hp.continuous U v.val
  have hA (v : T) : IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) (A v) :=
    ⟨H.smooth_discOn hp.continuous U (hT v.property) hU e,
     H.finite_inter_discOn hp.continuous U hp (hT v.property)⟩
  refine ⟨⋃ v, A v, IsSmoothHorizontalCurve.iUnion_of_disjoint hA
    (fun v v' h ↦ H.disjoint_discOn hp.continuous U (hT v.property) (hT v'.property)
      (fun eq ↦ h (Subtype.ext eq))), iUnion_subset fun v ↦
    preimage_mono (H.disc_subset (hT v.property)), subset_iUnion A ⟨_,mem_insert _ _⟩,?_⟩
  let f (r : Fin n) : fiberTube hp.continuous U :=
    ⟨H.point (w r),show p (H.point (w r)) ∈ U by rw [H.point_fiber (hw r)]; exact hb⟩
  refine ⟨f,fun r s h ↦ ?_,fun r ↦ ⟨H.point_fiber (hw r),
    mem_iUnion.mpr ⟨⟨w r,mem_insert_of_mem _ (mem_range_self _)⟩,H.point_mem_disc _⟩⟩⟩
  apply Fin.ext
  exact a.injective (Subtype.ext (H.injOn_point (hw r) (hw s) (congrArg Subtype.val h)))

end HorizontalBox

end ComplexGeometry
