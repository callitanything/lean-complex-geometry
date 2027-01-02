module

public import ComplexGeometry.Sheaf.Module.RationalExtension.Frame
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
import ComplexGeometry.Sheaf.Module.RationalExtension.PairFormulas

/-!
# Local freeness of rank two of the triangular extension
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RationalExtension

open CategoryTheory Opposite HolomorphicModule

variable {E : Type*} {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (T : RationalExtension X ι) {U V W : Opens X}

variable (E)

theorem isFreeTuple_frame (i : ι) : IsFreeTuple (T.frame E i) := by
  constructor
  · intro V e s p hp
    obtain ⟨f,hf⟩ := T.exists_frame_expansion (E := E) e s
    refine ⟨V,le_rfl,hp,?_⟩
    apply (Submodule.mem_span_range_iff_exists_fun _).mpr
    refine ⟨f,?_⟩
    exact hf.trans (restrict_self (T.moduleSheaf E) s).symm
  · intro V e f hf j
    change (∑ k, f k • restrict (T.moduleSheaf E) e (T.frame E i k)) = 0 at hf
    rw [T.frame_sum] at hf
    have he := T.inFrame_eq_zero e (f 0) (f 1) hf
    fin_cases j
    · exact he.1
    · exact he.2

theorem exists_isFreeTuple (p : X) :
    ∃ (V : Opens X) (_ : p ∈ V) (s : Fin 2 → onOpen (T.moduleSheaf E) V),
      IsFreeTuple s :=
  ⟨_,T.mem_domain p,_,T.isFreeTuple_frame E (T.indexAt p)⟩

end ComplexGeometry.RationalExtension
