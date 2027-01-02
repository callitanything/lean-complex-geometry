module

public import ComplexGeometry.Divisor.LineBundle.DivisorFrames
import ComplexGeometry.Divisor.LineBundle.DivisorTrivialization

/-!
# An injective evaluation from global generation by each nonzero section
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer holomorphicGerms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {U V : Opens M} {x : M}
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

open scoped moduleStalk

namespace LineCocycle

variable {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ} {s : L.sections}

open Module

namespace DivisorFrames

variable (F : DivisorFrames s A) (hx : s.val x = 0)
  (h : ∀ u : moduleCohomology A 0, u ≠ 0 →
    ∀ y, IsDivisorGenerator s (cohomologyZeroGerm A y u))

/-- Evaluation in the preferred frame at a support point. -/
def evaluate : moduleCohomology A 0 →ₗ[ℂ] ℂ :=
  (F.eval hx).comp (cohomologyZeroGerm A x)

theorem evaluate_ne_zero_iff (u : moduleCohomology A 0) :
    F.evaluate hx u ≠ 0 ↔ IsDivisorGenerator s (cohomologyZeroGerm A x u) :=
  (F.generator x x).eval_ne_zero_iff hx _

include h in
theorem injective_evaluate_of_generators : Injective (F.evaluate hx) :=
  LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr fun u hu ↦
    Classical.byContradiction fun hn ↦ ((F.evaluate_ne_zero_iff hx u).mpr (h u hn x)) hu

include F hx h in
theorem finiteDimensional_of_generators : FiniteDimensional ℂ (moduleCohomology A 0) :=
  FiniteDimensional.of_injective _ (F.injective_evaluate_of_generators hx h)

include F hx h in
theorem finrank_le_one_of_generators : finrank ℂ (moduleCohomology A 0) ≤ 1 := by
  simpa using LinearMap.finrank_le_finrank_of_injective (F.injective_evaluate_of_generators hx h)

include F hx h in
theorem finrank_eq_one_iff_of_generators :
    finrank ℂ (moduleCohomology A 0) = 1 ↔ Nonempty (divisorStructureModule s ≅ A) := by
  let := F.finiteDimensional_of_generators hx h
  rw [F.isDivisorLine.trivial_iff]
  constructor
  · intro he
    have hn : Nontrivial (moduleCohomology A 0) := finrank_pos_iff.mp (he.symm ▸ Nat.zero_lt_one)
    obtain ⟨u,hu⟩ := exists_ne (0 : moduleCohomology A 0)
    exact ⟨u,h u hu⟩
  rintro ⟨u,hu⟩
  have hn : u ≠ 0 := fun he ↦ ((F.evaluate_ne_zero_iff hx u).mpr (hu x)) (by rw [he,map_zero])
  have : Nontrivial (moduleCohomology A 0) := ⟨u,0,hn⟩
  exact le_antisymm (F.finrank_le_one_of_generators hx h) (finrank_pos_iff.mpr inferInstance)

end DivisorFrames

end LineCocycle

end ComplexGeometry
