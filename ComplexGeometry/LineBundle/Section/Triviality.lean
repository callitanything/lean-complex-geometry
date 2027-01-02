module

import ComplexGeometry.Fibration.DirectImage.SmoothTrivialPullback
import ComplexGeometry.LineBundle.Picard.Pullback
public import ComplexGeometry.Fibration.DirectImage.TrivialRegularFiber

/-!
# Detecting line bundles on a section and the fibers of a proper submersion
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E F ι : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space M] [PreconnectedSpace M]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ) (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hc : ∀ b, IsConnected (p ⁻¹' {b})) {L : LineCocycle E M ι}
  {i : B → M} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ, E) ∞ i) (hs : p ∘ i = id)

include hpr hc hs in
theorem isTrivial_of_section_and_fibers
    (ht : ∀ b, L.IsTrivialOnRegularFiber e hp b (fun x _ ↦ hd x))
    (hiL : (L.pullback hi).IsTrivial) :
    L.IsTrivial := by
  obtain ⟨A, ⟨φ⟩⟩ := exists_iso_pullback_of_trivialOnFibers e hp hpr hd hc ht
  have hA : A.picardClass = 1 := by
    have h := congrArg (PicardGroup.pullback hi) φ.picardClass_eq
    rw [PicardGroup.pullback_picardClass hi L, (picardClass_eq_one_iff _).mpr hiL] at h
    have hc : PicardGroup.pullback hi ((A.pullback hp).picardClass) = A.picardClass := by
      rw [← PicardGroup.pullback_picardClass, ← MonoidHom.comp_apply,
        ← PicardGroup.pullback_comp]
      simp only [hs, PicardGroup.pullback_id, MonoidHom.id_apply]
    rw [hc] at h
    exact h
  apply (picardClass_eq_one_iff _).mp
  rw [← φ.picardClass_eq, ← PicardGroup.pullback_picardClass, hA, map_one]

end LineCocycle

end ComplexGeometry
