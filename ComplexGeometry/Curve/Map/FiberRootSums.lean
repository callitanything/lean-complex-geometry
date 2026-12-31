module

public import ComplexGeometry.Curve.Map.FiberRootCover

/-!
# Enumeration of the nearby fibers by the roots in all power charts
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti.RiemannSurface

namespace FiberPowerCharts

variable {D B : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
  [TopologicalSpace B] [ChartedSpace ℂ B]
  {q : D → B} {b : B}
variable (A : FiberPowerCharts q b)

open Polynomial

variable {A} {t : B}

/-- The indexing involves distinct roots, with no multiplicity factor. -/
theorem Covers.sum_roots [Fintype ↥(q ⁻¹' {b})] (h : A.Covers t) (T : Finset D)
    (hT : ∀ x, x ∈ T ↔ q x = t) (f : D → ℂ) :
    ∑ x ∈ T, f x =
      ∑ i : ↥(q ⁻¹' {b}), ∑ z ∈ nthRootsFinset (localMultiplicity q i.val) (curveParameter b t),
        f ((A.chart i).symm z) := by
  classical
  let S (i : ↥(q ⁻¹' {b})) := nthRootsFinset (localMultiplicity q i.val) (curveParameter b t)
  have he (i : ↥(q ⁻¹' {b})) (z : ℂ) (hz : z ∈ S i) :=
    (mem_nthRootsFinset (A.pos i) _).mp hz
  have hm (i : ↥(q ⁻¹' {b})) (z : ℂ) (hz : z ∈ S i) := h.roots i z (he i z hz)
  symm
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun iz _ ↦ (A.chart iz.1).symm iz.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨i,z⟩ hz
    exact (hT _).mpr (h.map_root i (he i z (Finset.mem_sigma.mp hz).2))
  · rintro ⟨i,z⟩ hz ⟨j,w⟩ hw heq
    have hzi := hm i z (Finset.mem_sigma.mp hz).2
    have hwj := hm j w (Finset.mem_sigma.mp hw).2
    change (A.chart i).symm z = (A.chart j).symm w at heq
    have hij := unique_index i j ((A.chart i).map_target hzi)
      (heq.symm ▸ (A.chart j).map_target hwj)
    subst j
    have hzw := (A.chart i).symm.injOn hzi hwj heq
    rw [hzw]
  · intro x hx
    have hxt := (hT x).mp hx
    obtain ⟨i,hxi⟩ := h.cover x hxt
    refine ⟨⟨i,A.chart i x⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩, (A.chart i).left_inv hxi⟩
    exact (mem_nthRootsFinset (A.pos i) _).mpr ((A.power i x hxi).symm.trans (congrArg _ hxt))

end FiberPowerCharts

end ComplexGeometry
