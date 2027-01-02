module

import ComplexGeometry.LineBundle.Exponential.AnalyticLogCochain
import ComplexGeometry.Sheaf.Cohomology.DegreeOne.FirstCechRepresentative
public import ComplexGeometry.LineBundle.Log.LogClass

/-!
# Exponentiating a holomorphic cohomology class
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology ANNS.LineClass

namespace ComplexGeometry

namespace LineCocycle

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Every additive class has a representative by transition logarithms
on the manifold itself. -/
theorem exists_logAtlas_holomorphicClass (x : holomorphicCohomology E M 1) :
    ∃ (L : LineCocycle E M M) (u : L.LogAtlas), u.holomorphicClass = x := by
  classical
  obtain ⟨U, hU, hu, z, hz, hx⟩ := exists_centered_cech_one (holomorphicAdditiveSheaf E M) x
  let L : LineCocycle E M M := {
    domain := U
    indexAt := id
    mem_domain := hU
    factor := fun i j x ↦ (Exp (HolomorphicCech.transition z j i x)).val
    regular := by
      intro i j
      change ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞
        (fun x ↦ Complex.exp (HolomorphicCech.transition z j i x * period)) _
      have ht : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (HolomorphicCech.transition z j i)
          (↑(U i) ∩ ↑(U j)) := (HolomorphicCech.regular_transition z j i).mono (by
            intro x hx
            exact ⟨hx.2, hx.1⟩)
      have hexp : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun w : ℂ ↦ Complex.exp (w * period)) :=
        ((Complex.contDiff_exp (𝕜 := ℂ)).comp
          ((contDiff_id : ContDiff ℂ ∞ (fun w : ℂ ↦ w)).mul contDiff_const)).contMDiff
      intro x hx
      exact hexp.contMDiffAt.comp_contMDiffWithinAt x (ht x hx)
    self := by
      intro i x hi
      have hh := HolomorphicCech.transition_add z hz i i i x hi hi hi
      have hzero : HolomorphicCech.transition z i i x = 0 := by linear_combination hh
      rw [hzero]
      change (Exp 0).val = 1
      rw [exp_zero]
      rfl
    comp := by
      intro i j k x hi hj hk
      have hh := HolomorphicCech.transition_add z hz k j i x hk hj hi
      change (Exp (HolomorphicCech.transition z k i x)).val =
        (Exp (HolomorphicCech.transition z k j x)).val *
          (Exp (HolomorphicCech.transition z j i x)).val
      rw [← Units.val_mul, ← exp_add, hh] }
  let u : L.LogAtlas := {
    U := U
    mem := hU
    le := fun _ ↦ le_rfl
    log := HolomorphicCech.transition z
    regular := HolomorphicCech.regular_transition z
    exp := fun _ _ _ _ _ ↦ rfl
    add := HolomorphicCech.transition_add z hz }
  have he : u.cochain = z := by
    funext t
    change (show HolomorphicFunction E (meet (X := TopCat.of M) U t : Opens M) from u.cochain t) =
      (show HolomorphicFunction E (meet (X := TopCat.of M) U t : Opens M) from z t)
    ext w
    exact HolomorphicCech.transition_apply z t w
  refine ⟨L, u, ?_⟩
  change kappa (holomorphicAdditiveSheaf E M) 1 u.iSup_eq_top (cl u.cochain u.closed) = x
  simpa only [he] using hx

end LineCocycle

end ComplexGeometry
