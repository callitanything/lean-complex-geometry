module

import ComplexGeometry.LineBundle.Meromorphic.PullbackQuotient
public import ComplexGeometry.Manifold.Meromorphic.Pullback
import ComplexGeometry.LineBundle.Meromorphic.ReducedPencil

/-!
# Identity and composition for meromorphic pullback
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.meromorphicFunctions

open MeromorphicFunction

variable {E F : Type*} {X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  {p : X → Y} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  [ConnectedSpace X] (hs : Surjective p)

open LineCocycle

omit [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,F) ∞ Y] in
@[simp] theorem pullback_id (f : meromorphicFunctions E X) :
    pullback (contMDiff_id (I := 𝓘(ℂ,E)) (M := X)) surjective_id f = f := by
  apply (isPullback_pullback _ _ f).unique _ continuous_id
  intro x
  obtain ⟨a,b,h⟩ := exists_representatives f x
  exact ⟨a,b,h.self_of_nhds,h.self_of_nhds⟩

/-- A common global denominator works for the direct and the two
successive pullbacks. -/
theorem pullback_comp [ConnectedSpace Y]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    {Z : Type} [TopologicalSpace Z] [ChartedSpace G Z] [IsManifold 𝓘(ℂ,G) ∞ Z]
    {q : Y → Z} (hq : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,G) ∞ q) (ht : Surjective q)
    (f : meromorphicFunctions G Z) :
    pullback (hq.comp hp) (ht.comp hs) f = pullback hp hs (pullback hq ht f) := by
  obtain ⟨L,s,t,hd,rfl,_⟩ := exists_reduced_sections f
  rw [pullback_meromorphicQuotient,pullback_meromorphicQuotient,pullback_meromorphicQuotient]
  rfl

end ComplexGeometry.meromorphicFunctions
