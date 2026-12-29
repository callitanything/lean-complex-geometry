module

public import ComplexGeometry.Manifold.VectorBundle.ZeroSet.SphereExtension
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.DirectionDegree
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.TopHomology
public import TauCeti.Geometry.Sphere.Connected

/-!
# Extending directions when the boundary degree vanishes
-/

@[expose] public noncomputable section

open ContinuousMap CategoryTheory AlgebraicTopology Metric TauCeti
open scoped Topology.Homotopy
namespace ComplexGeometry.SurfaceAnalysis

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option backward.isDefEq.respectTransparency false

theorem top_map_of_degree_zero {X E : Type} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [CompactSpace X] [ConnectedSpace X] {n : ℕ}
    (hE : Module.finrank ℝ E = n) (f : C(X,X))
    (hf : ∀ o : HomologicalOrientation X E n, o.degree o hE f = 0) :
    singularHomologyMap ℤ n f = 0 := by
  ext γ
  rw [LinearMap.zero_apply]
  by_cases hz : γ = 0
  · rw [hz, map_zero]
  let e := (uliftIntHomologyIso (TopCat.of X) n).toLinearEquiv
  have hn : e.symm γ ≠ 0 := fun h ↦ hz (e.symm.map_eq_zero_iff.mp h)
  obtain ⟨o⟩ := nonempty_homologicalOrientation_of_ne_zero hE hn
  obtain ⟨z,hz⟩ := (o.intFundamentalClassEquiv hE).surjective γ
  rw [o.intFundamentalClassEquiv_apply] at hz
  have h : singularHomologyMap ℤ n f (o.intFundamentalClass hE) = 0 := by
    have hmap := o.map_uliftIntIso_mapFundamentalClass hE f
    rw [o.mapFundamentalClass_eq_degree_smul o hE hE f, hf o, zero_smul, map_zero] at hmap
    exact hmap.symm
  rw [← hz, map_zsmul, h]
  rw [zsmul_zero]
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin (n+3))
local notation "W" => EuclideanSpace ℝ (Fin (n+2))

/-- Vanishing of the local degree in a coordinate ball lets us fill the
direction map without choosing an orientation of its boundary. -/
theorem extend_directions [Fact (Module.finrank ℝ V = n+2+1)]
    (o : HomologicalOrientation V V (n+2+1))
    {f : C(V,V)} (hn : ∀ z, 1 ≤ ‖z‖ → f z ≠ 0)
    (hd : o.localDegree o Fact.out f 0 = 0)
    {u : C(sphere (0 : V) 1,sphere (0 : V) 1)}
    (hu : ∀ v : sphere (0 : V) 1, (u v : V) = NormedSpace.normalize (f (v : V))) :
    ∃ G : C(closedBall (0 : V) 1,sphere (0 : V) 1),
      ∀ y : sphere (0 : V) 1, G ⟨y, sphere_subset_closedBall y.property⟩ = u y := by
  have : ConnectedSpace (sphere (0 : V) 1) := connectedSpace_sphere (n := n+2)
  apply extends_of_top_map_zero
  refine top_map_of_degree_zero (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n+2)) u ?_
  intro oS
  refine Eq.trans ?_ hd
  symm
  exact HomologicalOrientation.localDegree_eq_degree_of_forall_sphere_eq o oS (p := 0)
    zero_lt_one (fun z h ↦ hn z (by simpa using h)) (fun v ↦ by simpa using hu v)

end ComplexGeometry.SurfaceAnalysis
