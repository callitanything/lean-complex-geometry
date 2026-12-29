module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Nonvanishing
public import TauCeti.Geometry.Manifold.VectorBundle.Section.EulerNumber
public import TauCeti.AlgebraicTopology.Sphere.PointedMap
public import TauCeti.Topology.Homotopy.Extension.Ball

/-!
# Extension over a ball from vanishing on top homology
-/

@[expose] public noncomputable section

open ContinuousMap CategoryTheory AlgebraicTopology Metric TauCeti
open scoped Topology.Homotopy
namespace ComplexGeometry.SurfaceAnalysis

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin (n+3))

/-- A boundary map with zero action on top homology extends over the ball.
Composing with a constant map on the source avoids a separate calculation of
the reduced homology of a point. -/
theorem extends_of_top_map_zero (f : C(sphere (0 : V) 1, sphere (0 : V) 1))
    (hf : singularHomologyMap ℤ (n+2) f = 0) :
    ∃ G : C(closedBall (0 : V) 1, sphere (0 : V) 1),
      ∀ y : sphere (0 : V) 1, G ⟨y, sphere_subset_closedBall y.property⟩ = f y := by
  let x := sphereNorthPole (n+2)
  let g := ContinuousMap.const (sphere (0 : V) 1) x
  have he : singularHomologyMap ℤ (n+2) f = singularHomologyMap ℤ (n+2) (f.comp g) := by
    ext y
    rw [singularHomologyMap_comp, hf]
    simp
  have hh := ContinuousMap.homotopicRel_of_singularHomologyMap_eq (n := n) (x := f x) (f := f) (g := f.comp g)
    (fun k hk ↦ subsingleton_homotopyGroup_sphere_of_lt (n := n+2)
      (by simp) (by simpa using hk) _) rfl rfl he
  exact f.nullhomotopic_iff_exists_extension_closedBall.mp ⟨f x, hh.homotopic⟩

end ComplexGeometry.SurfaceAnalysis
