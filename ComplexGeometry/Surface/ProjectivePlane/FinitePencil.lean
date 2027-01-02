module

public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection
import ComplexGeometry.Surface.Intersection.Local.TransverseLength

/-!
# The intersection of two sections of mixed degree one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X]
variable {d : finrank ℂ E = 2} {ι κ : Type*}

theorem exists_unique_transverse_of_finite
    {L : LineCocycle E X ι} {K : LineCocycle E X κ}
    {s : L.sections} {t : K.sections}
    (hu : L.intersectionNumber d K = 1) (hs : Dense {x | s.val x ≠ 0})
    (hf : (commonZeros s t).Finite) :
    ∃ x, commonZeros s t = {x} ∧
      Injective ((sectionDifferential s x).prod (sectionDifferential t x)) := by
  classical
  have hb := ncard_commonZeros_le_intersectionNumber d hs hf
  have hn := (intersectionNumber_pos_iff d hs hf).mp (by omega)
  have hpos := (Set.ncard_pos hf).mpr hn
  obtain ⟨x,hx⟩ := Set.ncard_eq_one.mp (show (commonZeros s t).ncard = 1 by omega)
  have hx' : x ∈ commonZeros s t := hx.symm ▸ mem_singleton _
  refine ⟨x,hx,?_⟩
  let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,d])
  apply (localIntersection_eq_one_iff e hx'.1 hx'.2).mp
  have he : hf.toFinset = {x} := by ext y; simp [hx]
  rw [intersectionNumber_eq_sum_commonZeros d hs hf,he,Finset.sum_singleton] at hu
  exact_mod_cast hu

end ComplexGeometry.LineCocycle
