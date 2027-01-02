module

import ComplexGeometry.LineBundle.Log.LogCoboundary
import ComplexGeometry.Manifold.Covering.Lift.HolomorphicAverage
import ComplexGeometry.LineBundle.Log.LogPullback
public import ComplexGeometry.LineBundle.Log.LogClass
import ComplexGeometry.LineBundle.Log.LogPrimitive

/-!
# Descent of a holomorphic primitive by the normalized trace
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle.LogAtlas

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
  (u : L.LogAtlas)
  {F : Type*} {N : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace N] [ChartedSpace F N] {p : N → M}
  (hp : IsLocalDiffeomorph 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ p) (hc : IsCoveringMap p)
  {d : ℕ} (hd : 0 < d) (hcard : ∀ y, Nat.card {x : N // p x = y} = d)

include hc hd hcard in
theorem eq_zero_of_finite_cover
    (hz : holomorphicCohomologyPullback hp.contMDiff 1 u.holomorphicClass = 0) :
    u.holomorphicClass = 0 := by
  classical
  have hpull : (u.pullback hp.contMDiff).holomorphicClass = 0 := by
    rw [u.pullback_holomorphicClass, hz]
  obtain ⟨g, hg, he⟩ := (u.pullback hp.contMDiff).exists_primitive hpull
  let a (y : M) : Fin d ≃ {x : N // p x = y} := by
    letI : Finite {x : N // p x = y} := Nat.finite_of_card_ne_zero (by rw [hcard y]; exact hd.ne')
    letI : Fintype {x : N // p x = y} := Fintype.ofFinite _
    exact (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans (hcard y))).symm
  let s (y : M) : N := (a y ⟨0, hd⟩).val
  have hsection (y : M) : p (s y) = y := (a y ⟨0, hd⟩).property
  apply u.holomorphicClass_eq_zero_of_primitive (fun i ↦ fiberAverage a (g (s i)))
  · intro i
    apply contMDiffOn_fiberAverage hp hc hd a
    have hgi := hg (s i)
    change ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ) ∞ (g (s i))
      (p ⁻¹' (u.U (p (s i)) : Set M)) at hgi
    simpa only [hsection] using hgi
  · intro i j y hi hj
    apply fiberAverage_sub_eq a hd
    intro x hx
    have hix : x ∈ (u.pullback hp.contMDiff).U (s i) := by
      change p x ∈ u.U (p (s i))
      simpa only [hsection, hx] using hi
    have hjx : x ∈ (u.pullback hp.contMDiff).U (s j) := by
      change p x ∈ u.U (p (s j))
      simpa only [hsection, hx] using hj
    have hh := he (s i) (s j) x hix hjx
    change g (s j) x - g (s i) x = u.log (p (s i)) (p (s j)) (p x) at hh
    simpa only [hsection, hx] using hh

end LineCocycle.LogAtlas

end ComplexGeometry
