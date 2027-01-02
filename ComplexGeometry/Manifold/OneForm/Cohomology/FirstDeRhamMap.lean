module

public import ComplexGeometry.Manifold.OneForm.Cohomology.FirstDeRham
import ComplexGeometry.Manifold.OneForm.Integral.OneFormNaturality
import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormPoincare
import ComplexGeometry.Topology.Homology.DegreeOne.HomologySurjection

/-!
# Contravariance in degree one

For a continuous map use the comparison with homology characters.
For a smooth map this gives the ordinary pullback of representatives.
-/

@[expose] public noncomputable section

open Function Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

universe u

variable {E F : Type*} {M N : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]

theorem RealOneForm.Closed.pullback {α : RealOneForm E M} (h : α.Closed) {f : N → M}
    (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f) : (α.pullback F f).Closed :=
  (h.locallyExact.pullback hf).closed

variable [PathConnectedSpace M] [PathConnectedSpace N]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]

variable (E F) in
def firstDeRhamPullback (f : C(N,M)) :
    FirstDeRham E M →ₗ[ℝ] FirstDeRham F N where
  toFun a := (firstDeRhamEquiv F N).symm ((firstDeRhamEquiv E M a).comp (FirstHomology.map f))
  map_add' a b := by rw [map_add,AddMonoidHom.add_comp,map_add]
  map_smul' r a := by rw [map_smul,AddMonoidHom.smul_comp,map_smul]; rfl

theorem firstDeRhamEquiv_pullback (f : C(N,M)) (a : FirstDeRham E M) :
    firstDeRhamEquiv F N (firstDeRhamPullback E F f a) =
      (firstDeRhamEquiv E M a).comp (FirstHomology.map f) :=
  (firstDeRhamEquiv F N).apply_symm_apply _

theorem firstDeRhamPullback_mk {f : N → M} (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f)
    (α : closedOneForms E M) :
    firstDeRhamPullback E F (⟨f,hf.continuous⟩ : C(N,M)) (Submodule.Quotient.mk α) =
      Submodule.Quotient.mk (⟨α.val.pullback F f,
        (mem_closedOneForms.mp α.property).pullback hf⟩ : closedOneForms F N) := by
  apply (firstDeRhamEquiv F N).injective
  rw [firstDeRhamEquiv_pullback]
  exact ((isPeriod_firstDeRhamEquiv E M α).pullback hf).unique
    (isPeriod_firstDeRhamEquiv F N ⟨_,(mem_closedOneForms.mp α.property).pullback hf⟩)

theorem injective_firstDeRhamPullback {f : C(N,M)} (h : Surjective (FirstHomology.map f)) :
    Injective (firstDeRhamPullback E F f) := by
  intro a b e
  apply (firstDeRhamEquiv E M).injective
  apply injective_firstHomology_precomp ℝ h
  exact ((firstDeRhamEquiv_pullback (F := F) f a).symm.trans
    (congrArg (firstDeRhamEquiv F N) e)).trans (firstDeRhamEquiv_pullback f b)

theorem firstDeRhamPullback_id (a : FirstDeRham E M) :
    firstDeRhamPullback E E (ContinuousMap.id M) a = a := by
  apply (firstDeRhamEquiv E M).injective
  rw [firstDeRhamEquiv_pullback]
  ext x
  exact congrArg (firstDeRhamEquiv E M a) (FirstHomology.map_id x)

theorem firstDeRhamPullback_comp {G : Type*} {P : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace P] [ChartedSpace G P] [IsManifold 𝓘(ℝ,G) ∞ P] [PathConnectedSpace P]
    [FiniteDimensional ℝ G] [T2Space P] [SigmaCompactSpace P]
    (f : C(N,M)) (g : C(P,N)) (a : FirstDeRham E M) :
    firstDeRhamPullback E G (f.comp g) a =
      firstDeRhamPullback F G g (firstDeRhamPullback E F f a) := by
  apply (firstDeRhamEquiv G P).injective
  rw [firstDeRhamEquiv_pullback,firstDeRhamEquiv_pullback,firstDeRhamEquiv_pullback]
  ext x
  exact congrArg (firstDeRhamEquiv E M a) (FirstHomology.map_comp g f x)

end ComplexGeometry
