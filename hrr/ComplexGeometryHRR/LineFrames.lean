module

public import ComplexGeometry.Sheaf.Module.Coordinates.TupleLocalTest
public import ComplexGeometry.Sheaf.Module.Rank.LocalFrames
public import ComplexGeometry.LineBundle.Sheaf.RecoverFrame

@[expose] public section

open ComplexGeometry ComplexGeometry.HolomorphicModule
open TopologicalSpace CategoryTheory

namespace IndexInterop.LineFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]

theorem frame_singleton {N : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
    {U : Opens M} {s : onOpen N U} (hs : IsFrame N s) :
    IsFreeTuple (fun _ : Fin 1 ↦ s) := by
  apply isFreeTuple_of_locally_bijective
  intro x hx
  refine ⟨U, hx, fun V i _ ↦ ?_⟩
  simp only [Fin.sum_univ_one]
  have h : Function.Bijective (fun f : Fin 1 → HolomorphicFunction E V ↦ f 0) := by
    constructor
    · intro f g he
      funext j
      rw [Subsingleton.elim j 0]
      exact he
    · exact fun f ↦ ⟨fun _ ↦ f, rfl⟩
  exact (hs i).comp h

theorem line_frames {ι : Type*} (L : LineCocycle E M ι) :
    HasLocalFrames L.moduleSheaf 1 := by
  intro x
  let c := L.frameCover
  exact ⟨_, c.mem_domain x, _, frame_singleton (c.basis (c.indexAt x))⟩


end IndexInterop.LineFrame
