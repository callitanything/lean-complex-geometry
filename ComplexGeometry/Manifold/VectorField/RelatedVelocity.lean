module

public import ComplexGeometry.Manifold.VectorField.VelocityDifferential
public import ComplexGeometry.Manifold.Flow.Local.HolomorphicTrajectory
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Holomorphic vector fields related by a local biholomorphism
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  {q : Y → X} {V : X → E} {W : Y → F}

omit [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ,F) ∞ Y] in
theorem IsHolomorphicTrajectory.map {γ : ℂ → Y} (hγ : IsHolomorphicTrajectory W γ)
    (hq : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ q)
    (hr : ∀ y, modelDifferential F E q y (W y) = V (q y)) :
    IsHolomorphicTrajectory V (q ∘ γ) := by
  refine ⟨hq.comp hγ.holomorphic,fun z ↦ ?_⟩
  have he : modelDifferential ℂ E (q ∘ γ) z 1 =
      modelDifferential F E q (γ z) (modelDifferential ℂ F γ z 1) :=
    DFunLike.congr_fun (mfderiv_comp z (hq.mdifferentiableAt (by simp))
      (hγ.holomorphic.mdifferentiableAt (by simp))) (1 : ℂ)
  rw [he,hγ.velocity,hr]
  rfl

theorem isHolomorphicVectorFieldAt_of_related {y : Y}
    (hq : IsLocalDiffeomorphAt 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ q y)
    (hv : IsHolomorphicVectorFieldAt V (q y))
    (hr : ∀ᶠ z in 𝓝 y, modelDifferential F E q z (W z) = V (q z)) :
    IsHolomorphicVectorFieldAt W y := by
  let g := hq.localInverse
  have hs : ∀ᶠ z in 𝓝 y, z ∈ g.target :=
    g.open_target.mem_nhds hq.localInverse_mem_target
  have hg : ∀ᶠ z in 𝓝 y, q z ∈ g.source :=
    hq.contMDiffAt.continuousAt.eventually (g.open_source.eventually_mem hq.localInverse_mem_source)
  have he : g ∘ q =ᶠ[𝓝 y] id := hq.localInverse_eventuallyEq_left
  have h := (hv.differential hq.contMDiffAt_localInverse).comp y hq.contMDiffAt
  apply h.congr_of_eventuallyEq
  filter_upwards [hr,hs,hg,he.eventuallyEq_nhds] with z hz hsz hgz hez
  have hqz := (g.symm.isLocalDiffeomorphAt _ _ _ hsz).contMDiffAt
  have hdz : ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ q z :=
    hqz.congr_of_eventuallyEq (g.open_target.eventually_mem hsz |>.mono fun t ht ↦
      (congrArg q (g.right_inv ht).symm).trans (hq.localInverse_right_inv (g.symm.map_source ht)))
  have hgz' := (g.isLocalDiffeomorphAt _ _ _ hgz).contMDiffAt
  have hd := mfderiv_comp z (hgz'.mdifferentiableAt (by simp))
    (hdz.mdifferentiableAt (by simp))
  rw [((hasMFDerivAt_id (I := 𝓘(ℂ,F)) z).congr_of_eventuallyEq_abuse hez).mfderiv] at hd
  have hvel : modelDifferential E F g (q z) (V (q z)) = W z := by
    rw [← hz]
    exact (DFunLike.congr_fun hd (W z)).symm
  change chartVelocity W y z = tangentCoordChange 𝓘(ℂ,F) (g (q z)) (g (q y)) (g (q z))
    (modelDifferential E F g (q z) (V (q z)))
  rw [hvel,show g (q z) = z from hez.eq_of_nhds,show g (q y) = y from he.eq_of_nhds]
  rfl

end ComplexGeometry
