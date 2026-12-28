module

public import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalDisc

/-!
# Removing all disc boundaries over a single open set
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

def boundary : Set X :=
  H.chart.symm '' (H.parameters ×ˢ sphere (0 : ℂ) H.radius)

theorem boundary_compact : IsCompact H.boundary := by
  have ht : IsCompact H.parameters := isCompact_closedBall _ _
  apply (ht.prod (isCompact_sphere _ _)).image_of_continuousOn
  rintro ⟨w,z⟩ ⟨hw,hz⟩
  have h := H.mem_box hw (sphere_subset_closedBall hz)
  exact (H.chart.symm.isLocalDiffeomorphAt _ _ _ (H.inside h)).contMDiffAt.continuousAt.continuousWithinAt

theorem notMem_image_boundary : b ∉ p '' H.boundary := by
  rintro ⟨_,⟨⟨w,z⟩,⟨hw,hz⟩,rfl⟩,he⟩
  have h : z = 0 := (H.fibre _ (H.mem_box hw (sphere_subset_closedBall hz))).mp he
  exact H.pos.ne' (by simpa [h,mem_sphere] using (show dist z 0 = H.radius from hz).symm)

variable [T2Space B] (hp : Continuous p)

/-- All the closed discs have their boundary outside this tube. -/
def baseOpen : Opens B :=
  ⟨(p '' H.boundary)ᶜ,(H.boundary_compact.image hp).isClosed.isOpen_compl⟩

theorem mem_baseOpen : b ∈ H.baseOpen hp := H.notMem_image_boundary

theorem interior_of_mem_baseOpen {w z : ℂ} (hw : w ∈ H.parameters)
    (hz : z ∈ closedBall 0 H.radius) (hy : p (H.chart.symm (w,z)) ∈ H.baseOpen hp) :
    z ∈ ball 0 H.radius := by
  apply lt_of_le_of_ne (show dist z 0 ≤ H.radius from hz)
  exact fun he ↦ hy ⟨_,⟨(w,z),⟨hw,show z ∈ sphere (0 : ℂ) H.radius from he⟩,rfl⟩,rfl⟩

end HorizontalBox

end ComplexGeometry
