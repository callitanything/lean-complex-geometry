module
public import ComplexGeometry.Manifold.Covering.Lift.HolomorphicLiftGerms
public import ComplexGeometry.Manifold.Covering.Lift.LiftAtlas
public import ComplexGeometry.Manifold.Open.OpenExtension

public noncomputable section
open CategoryTheory Opposite TopologicalSpace Function Set Filter IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry

variable {E X D B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  (p : X → B) (q : D → B)

omit [IsManifold 𝓘(ℂ) ∞ D] in
/-- On the atlas lifted along the covering projection, evaluation of lift germs is holomorphic. -/
theorem holomorphicLiftValue_contMDiff_of_cover
    (hπ : IsCoveringMap (holomorphicLiftBase E p q)) :
    letI : ChartedSpace E (HolomorphicLiftSpace E p q) := liftAtlas E hπ.isLocalHomeomorph
    letI : IsManifold 𝓘(ℂ,E) ∞ (HolomorphicLiftSpace E p q) :=
      isManifold_liftAtlas hπ.isLocalHomeomorph
    ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (holomorphicLiftValue E p q) := by
  let : ChartedSpace E (HolomorphicLiftSpace E p q) := liftAtlas E hπ.isLocalHomeomorph
  let : IsManifold 𝓘(ℂ,E) ∞ (HolomorphicLiftSpace E p q) := isManifold_liftAtlas hπ.isLocalHomeomorph
  have hbase : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (holomorphicLiftBase E p q) :=
    (isLocalDiffeomorph_liftAtlas hπ.isLocalHomeomorph).contMDiff
  intro y
  obtain ⟨U,hy,s,hs⟩ := (holomorphicLiftSheaf E p q).presheaf.exists_germ_eq y.germ
  have hsm : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ s.val := s.property.1
  obtain ⟨f,hf,hfx⟩ := exists_contMDiffAt_open_extension U s.val hsm y.base hy
  apply (hfx.comp y (hbase y)).congr_of_eventuallyEq
  filter_upwards [y.eventually_nhds hy s hs] with z ⟨hz,hz'⟩
  change holomorphicLiftValue E p q z = f z.base
  rw [holomorphicLiftValue, hz', TopCat.stalkToFiber_germ]
  exact (hf ⟨z.base,hz⟩).symm
end ComplexGeometry
