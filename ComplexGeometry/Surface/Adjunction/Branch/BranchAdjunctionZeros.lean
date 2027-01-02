module

import ComplexGeometry.Divisor.Reduced.ReducedSmoothEquation
public import ComplexGeometry.Surface.Adjunction.Branch.BranchAdjunction
import ComplexGeometry.AnalyticSet.Hypersurface.HypersurfaceEquation
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Manifold.Immersion.ImmersionSlice
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
# Where the adjunction map of a branch vanishes
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [IsManifold 𝓘(ℂ,E) ∞ X] {i : B → X}

namespace LineCocycle

variable {ι : Type*} {L : LineCocycle E X ι} (s : L.sections)
  (e : Basis (Fin 2) ℂ E) (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)
  (hinj : ∀ b, Injective (modelDifferential ℂ E i b)) (hz : ∀ b, s.val (i b) = 0)

omit [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ) ∞ B] in
theorem branchMultiplier_eq_zero_iff (b : B) :
    branchMultiplier s e hi hinj hz b = 0 ↔ sectionDifferential s (i b) = 0 := by
  constructor
  · intro h
    ext v
    rw [← branchMultiplier_eq s e hi hinj hz,h,zero_mul,LinearMap.zero_apply]
  · intro h
    obtain ⟨v,hv⟩ := planeArea_exists_ne_zero e
      (show modelDifferential ℂ E i b 1 ≠ 0 from (map_ne_zero_iff _ (hinj b)).mpr one_ne_zero)
    exact (mul_eq_zero.mp ((branchMultiplier_eq s e hi hinj hz b v).trans
      (DFunLike.congr_fun h v))).resolve_right hv

variable [FiniteDimensional ℂ E] {S : Set X} (hr : L.IsReducedSection s S)

include hr in
theorem branchAdjunction_ne_zero_iff (b : B) (hb : i b ∈ S) :
    (branchAdjunction s e hi hinj hz).val b ≠ 0 ↔ IsHolomorphicSliceAt ℂ ℂ E S (i b) := by
  rw [branchAdjunction_apply,ne_eq,branchMultiplier_eq_zero_iff,
    ← ne_eq,← LinearMap.surjective_iff_ne_zero]
  refine ⟨fun hs ↦ ?_,hr.surjective_of_slice hb⟩
  have he := hr _ _ (L.mem_domain (i b))
  have hreg : IsRegularEquationAt E S (L.coeff s.val (L.indexAt (i b))) (i b) :=
    ⟨he.regular,he.support.mono fun _ h ↦ h.symm,fun _ ↦ hs⟩
  exact hreg.slice (LinearEquiv.ofFinrankEq _ _
    (by simp [finrank_prod,finrank_eq_card_basis e])) hb

end LineCocycle

end ComplexGeometry
