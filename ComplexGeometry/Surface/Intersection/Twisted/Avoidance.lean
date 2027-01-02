module

public import ComplexGeometry.Surface.Intersection.Twisted.Cutoff
public import ComplexGeometry.LineBundle.Bundle

/-!
# A continuous line section nonzero on a prescribed finite set
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

variable {X ι : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (L : LineCocycle E X ι)
open Bundle TopologicalSpace

variable [CompactSpace X] [T2Space X]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem avoid_finite {S : Set X} (hS : S.Finite) :
    ∃ s : X → ℂ, InCore L.bundleCore s ∧ ∀ y ∈ S, s y ≠ 0 := by
  classical
  let U (x : X) : Set X := (L.domain (L.indexAt x) : Set X) ∩ (S \ {x})ᶜ
  have hU (x : X) : IsOpen (U x) :=
    (L.domain _).isOpen.inter hS.sdiff.isClosed.isOpen_compl
  have hx (x : X) : ({x} : Set X) ⊆ U x := by
    exact singleton_subset_iff.mpr ⟨L.mem_domain x,by simp⟩
  choose c hc _ hs _ using fun x ↦
    exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton (hU x) (hx x)
  let t (x y : X) : ℂ := (c x y : ℂ) • L.bundleCore.coordChange (L.indexAt x) (L.indexAt y) y 1
  have ht (x : X) : InCore L.bundleCore (t x) :=
    localize L.bundleCore (L.indexAt x) (c x) (fun y hy ↦ (hs x hy).1)
      (v := fun _ ↦ 1) continuousOn_const
  refine ⟨_,inCore_sum L.bundleCore ht hS.toFinset,?_⟩
  intro y hy
  have hcy : c y y = 1 := hc y (mem_singleton y)
  rw [Finset.sum_eq_single_of_mem y (hS.mem_toFinset.mpr hy)]
  · unfold t
    rw [hcy,Complex.ofReal_one,one_smul]
    exact (L.bundleCore.coordChange_self (L.indexAt y) y (L.mem_domain y) 1).symm ▸ one_ne_zero
  · intro x _ hne
    have hn : y ∉ tsupport (c x) := fun h ↦ (hs x h).2 ⟨hy,Ne.symm hne⟩
    simp [t,image_eq_zero_of_notMem_tsupport hn]

end ComplexGeometry.SurfaceIndex
