module

public import ComplexGeometry.Sheaf.Module.RationalExtension.Sequence

/-!
# Exactness of the triangular extension on the original space
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RationalExtension

open CategoryTheory Opposite

variable {E : Type*} {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (T : RationalExtension X ι) {U V W : Opens X}

/-- The kernel on every open consists of a single holomorphic first coordinate. -/
theorem exists_axis_of_second_zero (s : T.sections E V) (hs : T.secondFunction s = 0) :
    ∃ g : HolomorphicFunction E V, T.axis g = s := by
  have hb (p : V) : (s.val p).2 = 0 :=
    congrArg (fun b : HolomorphicFunction E V ↦ b p) hs
  have ha (i : ι) : T.first s.val i = fun p ↦ (s.val p).1 := by
    funext p
    simp [first,hb]
  refine ⟨⟨fun p ↦ (s.val p).1, ?_⟩, ?_⟩
  · intro p
    rw [← ha (T.indexAt p)]
    exact (s.property p).2 _ (T.mem_domain p)
  · apply Subtype.ext
    funext p
    exact Prod.ext rfl (hb p).symm

variable (E)

/-- The quotient admits local lifts, without requiring global surjectivity on sections. -/
theorem shortExact : (T.shortComplex E).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ (T.mono_inclusion E) (T.epi_projection E)
  apply (Oka.Transfer.exact_iff _).mpr
  intro V s hs p hp
  obtain ⟨g,hg⟩ := T.exists_axis_of_second_zero (E := E) (V := V) s hs
  exact ⟨V, le_rfl, hp, g, hg.trans (Oka.Transfer.rst_id (T.moduleSheaf E) s).symm⟩

end ComplexGeometry.RationalExtension
