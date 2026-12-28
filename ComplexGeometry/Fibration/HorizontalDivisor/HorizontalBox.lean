module

public import ComplexGeometry.Manifold.Embedding.SliceCoordinates
public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection

/-!
# Closed transverse discs at smooth points of a fibre support
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Metric Manifold

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

/-- A product of closed discs inside a holomorphic chart. The second
coordinate cuts out the support of the fibre. Its multiplicity is unrestricted. -/
structure HorizontalBox (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] (p : X → B) (b : B) (x : X) where
  chart : PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) X (ℂ × ℂ) ∞
  source : x ∈ chart.source
  centre : (chart x).2 = 0
  radius : ℝ
  pos : 0 < radius
  inside : closedBall (chart x) radius ⊆ chart.target
  base : ∀ a ∈ closedBall (chart x) radius, p (chart.symm a) ∈ (chartAt ℂ b).source
  fibre : ∀ a ∈ closedBall (chart x) radius, p (chart.symm a) = b ↔ a.2 = 0

namespace HorizontalBox

variable (H : HorizontalBox E p b x)

def parameters : Set ℂ := closedBall (H.chart x).1 H.radius

def patch : Set X := H.chart.symm '' closedBall (H.chart x) H.radius

def disc (w : ℂ) : Set X :=
  (fun z ↦ H.chart.symm (w,z)) '' closedBall (0 : ℂ) H.radius

theorem mem_box {w z : ℂ} (hw : w ∈ H.parameters) (hz : z ∈ closedBall 0 H.radius) :
    (w,z) ∈ closedBall (H.chart x) H.radius := by
  change (w,z) ∈ closedBall ((H.chart x).1,(H.chart x).2) H.radius
  rw [← closedBall_prod_same,H.centre]
  exact ⟨hw,hz⟩

theorem disc_subset {w : ℂ} (hw : w ∈ H.parameters) : H.disc w ⊆ H.patch := by
  rintro y ⟨z,hz,rfl⟩
  exact ⟨(w,z),H.mem_box hw hz,rfl⟩

theorem mem_patch : x ∈ H.patch :=
  ⟨H.chart x,mem_closedBall_self H.pos.le,H.chart.left_inv H.source⟩

theorem centre_mem : (H.chart x).1 ∈ H.parameters := mem_closedBall_self H.pos.le

end HorizontalBox

end ComplexGeometry
