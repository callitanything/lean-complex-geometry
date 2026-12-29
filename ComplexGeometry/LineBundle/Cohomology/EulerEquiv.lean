module

public import ComplexGeometry.LineBundle.Cohomology.EquivPullback
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.LineBundle.Picard.Pullback

/-!
# Transport of Euler characteristics and orders across model spaces
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E F : Type*} {X Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace F Y]
  (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ Y) [T2Space X]
  {ι : Type*} (L : LineCocycle F Y ι)

theorem LineCocycle.holomorphicEulerChar_pullback_diffeomorph :
    (L.pullback φ.contMDiff).holomorphicEulerChar = L.holomorphicEulerChar := by
  obtain ⟨e,_⟩ := L.exists_cohomologyEquiv_of_equiv φ
  simp only [holomorphicEulerChar_def, fun q ↦ (e q).finrank_eq]

include φ in
theorem structureEulerChar_diffeomorph : structureEulerChar E X = structureEulerChar F Y :=
  (trivial F Y).holomorphicEulerChar_pullback_diffeomorph φ

omit [T2Space X] in
theorem LineCocycle.orderOf_pullback_diffeomorph :
    orderOf (L.pullback φ.contMDiff).picardClass = orderOf L.picardClass := by
  apply Nat.dvd_antisymm (L.orderOf_pullback_dvd φ.contMDiff)
  have h := (L.pullback φ.contMDiff).orderOf_pullback_dvd φ.symm.contMDiff
  have he : (L.pullback φ.contMDiff).pullback φ.symm.contMDiff = L := by
    rw [pullback_comp]
    have e : φ ∘ φ.symm = id := funext φ.apply_symm_apply
    exact (by congr 2)
  rwa [he] at h

end ComplexGeometry
