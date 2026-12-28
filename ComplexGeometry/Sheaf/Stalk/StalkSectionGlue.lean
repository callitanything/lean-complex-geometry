module

public import ComplexGeometry.Sheaf.Stalk.StalkSection
public import ComplexGeometry.Sheaf.Support.DiscreteStalks

/-!
# From locally representable stalk elements to global sections
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer holomorphicGerms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {U : Opens M} {x : M}
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

open Oka Oka.Grauert Oka.Grauert.AtPoint

theorem exists_cohomologyZeroGerm_of_forall_isStalkSectionAt
    {z : ∀ x, moduleStalk A x} (h : ∀ x, IsStalkSectionAt z x) :
    ∃ s : moduleCohomology A 0, ∀ x, cohomologyZeroGerm A x s = z x := by
  choose W hw t hv using h
  have compat (x y : M) (P : Opens M) (a : P ≤ W x) (b : P ≤ W y) :
      rst A a (t x) = rst A b (t y) := by
    apply eq_of_moduleGerm_eq
    intro p hp
    rw [moduleGerm_res,moduleGerm_res,hv,hv]
  obtain ⟨s,hs⟩ := Cartan.rr_glue (additiveSheaf A) W (fun _ ↦ le_top)
    (fun x _ ↦ ⟨x,hw x⟩) t compat
  obtain ⟨u,rfl⟩ := (moduleCohomologyZero A).surjective s
  refine ⟨u,fun x ↦ ?_⟩
  refine (moduleGerm_res (A := A) (U := ⊤) le_top (hw x) _).symm.trans ?_
  exact (congrArg (moduleGerm A (hw x)) (hs x)).trans (hv x x (hw x))

/-- A section over a neighbourhood of the support extends globally. -/
theorem exists_cohomologyZeroGerm_of_supported {Z : Set M} (hz : IsClosed Z)
    (h : ∀ x ∉ Z, Subsingleton (moduleStalk A x)) (hu : Z ⊆ U) (a : A.val.obj (op U)) :
    ∃ s : moduleCohomology A 0, ∀ x (hx : x ∈ U),
      cohomologyZeroGerm A x s = moduleGerm A hx a := by
  have h' : ∀ x, IsStalkSectionAt (sectionFamily A a) x := by
    intro x
    by_cases hx : x ∈ U
    · exact isStalkSectionAt_sectionFamily a hx
    exact ⟨⟨Zᶜ,hz.isOpen_compl⟩,mt (@hu x) hx,0,fun y hy ↦ (h y hy).elim _ _⟩
  obtain ⟨s,hs⟩ := exists_cohomologyZeroGerm_of_forall_isStalkSectionAt h'
  exact ⟨s,fun x hx ↦ (hs x).trans (sectionFamily_apply a hx)⟩

end ComplexGeometry
