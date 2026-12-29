module

public import ComplexGeometry.Manifold.Modification.ProperDominant
public import ComplexGeometry.Manifold.Modification.FiniteCentreModification
public import ComplexGeometry.Manifold.Covering.Lift.LocalLift
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.AnalyticLoci

/-!
# Regular singletons outside a finite set give a modification
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  {f : X → Y} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ f)
  [PreconnectedSpace X] [T2Space Y] [Infinite Y]

include hf in
theorem isModificationOffFinite_of_regular_singletons
    (hp : IsProperMap f) (hs : Surjective f) {S : Set Y} (hS : S.Finite)
    (hr : ∀ y ∉ S, ∃ x, f ⁻¹' {y} = {x} ∧ IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ f x) :
    IsModificationOffFinite E f := by
  let σ := surjInv hs
  have hσ (y : Y) : f (σ y) = y := surjInv_eq hs y
  have hu (y : Y) (hy : y ∉ S) (x : X) (hx : f x = y) : σ y = x := by
    obtain ⟨z,hz,_⟩ := hr y hy
    have h₁ : σ y ∈ ({z} : Set X) := hz ▸ (show σ y ∈ f ⁻¹' {y} from hσ y)
    have h₂ : x ∈ ({z} : Set X) := hz ▸ (show x ∈ f ⁻¹' {y} from hx)
    exact (mem_singleton_iff.mp h₁).trans (mem_singleton_iff.mp h₂).symm
  refine ⟨hf,hp,hs,S,σ,hS,?_,fun y _ ↦ hσ y,fun x hx ↦ hu _ hx x rfl,?_⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,hx,hi⟩ := hr y hy
    have hxy : f x = y := (show x ∈ f ⁻¹' {y} by rw [hx]; simp)
    subst y
    apply localDiffeomorphAt_congr_models hi.localInverse_isLocalDiffeomorphAt
    filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hy,
      hi.localInverse.open_source.mem_nhds hi.localInverse_mem_source] with z hz hz'
    exact (hu z hz _ (hi.localInverse_right_inv hz')).symm
  · have ha : IsAnalyticSubset E (f ⁻¹' S) := by
      rw [show f ⁻¹' S = ⋃ y ∈ S, f ⁻¹' {y} by ext; simp]
      exact isAnalyticSubset_biUnion_finite hS (fun y _ ↦ isAnalyticSubset_fibre hf y)
    have hne : f ⁻¹' S ≠ univ := by
      obtain ⟨y,hy⟩ := hS.exists_notMem
      obtain ⟨x,rfl⟩ := hs y
      exact fun he ↦ hy (show x ∈ f ⁻¹' S by rw [he]; trivial)
    exact (ha.dense_compl hne).mono fun x hx ↦ ⟨f x,hx,hu _ hx x rfl⟩

end ComplexGeometry
