module

import ComplexGeometry.Surface.ProjectivePlane.TransversePencil
import ComplexGeometry.LineBundle.Section.Differential.CenteredRatio
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine

/-!
# A point shared by two members cuts out their linear span
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}

variable (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
include hu hp

theorem injective_pair_at_zero_of_degree_one
    (hs : s ≠ 0) (ht : ∀ c : ℂ, t ≠ c • s) {x : M}
    (hxs : s.val x = 0) (hxt : t.val x = 0) :
    Injective ((sectionDifferential s x).prod (sectionDifferential t x)) := by
  obtain ⟨y,hy,hi⟩ := exists_unique_transverse_of_degree_one hu hp hs ht
  have hx : x ∈ commonZeros s t := ⟨hxs,hxt⟩
  rw [hy,mem_singleton_iff] at hx
  exact hx.symm ▸ hi

theorem exists_linear_combination_of_common_zero
    (hs : s ≠ 0) (ht : ∀ c : ℂ, t ≠ c • s) {x : M}
    (hxs : s.val x = 0) (hxt : t.val x = 0)
    {u : H.sections} (hxu : u.val x = 0) :
    ∃ a b : ℂ, u = a • s + b • t := by
  have hi := injective_pair_at_zero_of_degree_one hu hp hs ht hxs hxt
  have hj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [finrank_prod,d])).mp hi
  obtain ⟨v,hv⟩ := hj (0,1)
  have hvs : sectionDifferential s x v = 0 := congrArg Prod.fst hv
  have hvt : sectionDifferential t x v = 1 := congrArg Prod.snd hv
  let b := sectionDifferential u x v
  by_contra! hn
  have hw (a : ℂ) : u - b • t ≠ a • s :=
    fun he ↦ hn a b (sub_eq_iff_eq_add.mp he)
  have hxw : (u - b • t : H.sections).val x = 0 := by
    change u.val x - b * t.val x = 0
    rw [hxu,hxt,mul_zero,sub_zero]
  have hvw : sectionDifferential (u - b • t) x v = 0 := by
    rw [sectionDifferential_sub_smul,hvt,mul_one]
    exact sub_self _
  have hz : v = 0 := injective_pair_at_zero_of_degree_one hu hp hs hw hxs hxw (by
      rw [map_zero]; exact Prod.ext hvs hvw)
  exact zero_ne_one (by rw [hz,map_zero] at hvt; exact hvt)

end ComplexGeometry.LineCocycle
