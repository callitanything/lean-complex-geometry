module

public import ComplexGeometry.Manifold.Meromorphic.PullbackRelation
import ComplexGeometry.LineBundle.Meromorphic.ReducedPencil
public import ComplexGeometry.LineBundle.Meromorphic.MeromorphicQuotient
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Pulling back a quotient of two global sections
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open MeromorphicFunction

variable {E F : Type*} {X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  {p : X → Y} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)

namespace LineCocycle

variable {ι : Type*} {L : LineCocycle F Y ι} (s t : L.sections)
  (ht : Dense {y | t.val y ≠ 0})

include ht in
theorem isPullback_meromorphicQuotient (ht' : Dense {x | (L.pullbackSections hp t).val x ≠ 0}) :
    meromorphicFunctions.IsPullback p (meromorphicQuotient s t ht)
      (meromorphicQuotient (L.pullbackSections hp s) (L.pullbackSections hp t) ht') := by
  intro x
  exact ⟨L.coeff s.val (L.indexAt (p x)),L.coeff t.val (L.indexAt (p x)),
    representsAt_quotient_coeff s t ht (L.mem_domain (p x)),
    representsAt_quotient_coeff _ _ ht' ((L.pullback hp).mem_domain x)⟩

omit [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,F) ∞ Y] in
include ht in
theorem dense_nonzero_pullbackSections [ConnectedSpace X] (hs : Surjective p) :
    Dense {x | (L.pullbackSections hp t).val x ≠ 0} := by
  apply dense_nonzero
  intro h
  have hz := L.pullbackSections_injective hp hs (h.trans (map_zero _).symm)
  let : Nonempty Y := Nonempty.map p inferInstance
  obtain ⟨y,hy⟩ := ht.nonempty
  exact hy (congrArg (fun a : L.sections ↦ a.val y) hz)

end LineCocycle

open LineCocycle

namespace meromorphicFunctions

include hp in
theorem existsUnique_isPullback [ConnectedSpace X] (hs : Surjective p)
    (f : meromorphicFunctions F Y) :
    ∃! u : meromorphicFunctions E X, IsPullback p f u := by
  obtain ⟨L,s,t,ht,rfl,_⟩ := exists_reduced_sections f
  have h := isPullback_meromorphicQuotient hp s t ht (dense_nonzero_pullbackSections hp t ht hs)
  exact ⟨_,h,fun _ h' ↦ h'.unique h hp.continuous⟩

end meromorphicFunctions

end ComplexGeometry
