module

public import ComplexGeometry.Divisor.Restriction.DivisorThickening
import ComplexGeometry.Sheaf.Cohomology.Connecting.Basic
public import ComplexGeometry.Sheaf.Cohomology.Basic

/-!
# Restriction through the successive multiples of an effective divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits

namespace LineCocycle

variable {E ι μ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι}
  (s : L.sections) (N : LineCocycle E M μ) (r : ℕ)

def divisorThickeningMap (q : ℕ) :
    moduleCohomology (divisorModule (L.powSection s (r+1)) N) q →ₗ[ℂ]
      moduleCohomology (divisorModule (L.powSection s r) N) q :=
  moduleCohomologyMap q (divisorThickeningSequence s N r).g

theorem injective_divisorThickeningMap (q : ℕ) (hs : Dense {x | s.val x ≠ 0})
    (h : Subsingleton (moduleCohomology (divisorModule s ((L.power r).homLine N)) q)) :
    Injective (divisorThickeningMap s N r q) := by
  have he := moduleCohomologyMap_exact (shortExact_divisorThickeningSequence s N r hs) q
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  obtain ⟨a,rfl⟩ := (he x).mp hx
  rw [h.elim a 0]
  exact (moduleCohomologyMap q (divisorThickeningSequence s N r).f).map_zero

theorem exists_injective_divisorRestriction (q : ℕ) (hs : Dense {x | s.val x ≠ 0})
    (hr : 0 < r)
    (h : ∀ j : ℕ, 0 < j → j < r →
      Subsingleton (moduleCohomology (divisorModule s ((L.power j).homLine N)) q)) :
    ∃ f : moduleCohomology (divisorModule (L.powSection s r) N) q →ₗ[ℂ]
      moduleCohomology (divisorModule s N) q, Injective f := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hz : r = 0
    · subst r
      let e := moduleCohomologyEquiv q (divisorModulePowerOneIso s N)
      exact ⟨e.toLinearMap,e.injective⟩
    obtain ⟨f,hf⟩ := ih (by omega) (fun j hj hjr ↦ h j hj (by omega))
    exact ⟨f.comp (divisorThickeningMap s N r q),
      hf.comp (injective_divisorThickeningMap s N r q hs (h r (by omega) (by omega)))⟩

end LineCocycle

end ComplexGeometry
