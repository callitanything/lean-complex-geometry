module

import ComplexGeometry.Sheaf.Stalk.StalkExact
public import Oka.AbGlue
public import Oka.FiniteCohomology
public import ComplexGeometry.Sheaf.Cohomology.Euler.ModuleEulerChar
public import ComplexGeometry.Sheaf.Module.Local.ModuleStalk

/-!
# Cohomology for modules with closed discrete support
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite Module
open Oka Oka.Transfer Oka.Grauert Oka.Grauert.AtPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  {U V : Opens M} {x : M}

variable (A) in
/-- Every point has a neighborhood on which only its own stalk may be nonzero. -/
def HasDiscreteStalkSupport : Prop :=
  ∀ x : M, ∃ V : Opens M, x ∈ V ∧ ∀ y ∈ V, y ≠ x → Subsingleton (moduleStalk A y)

theorem hasDiscreteStalkSupport_of_finite [T1Space M] {S : Set M} (hf : S.Finite)
    (h : ∀ x ∉ S, Subsingleton (moduleStalk A x)) : HasDiscreteStalkSupport A := by
  intro x
  refine ⟨⟨(S \ {x})ᶜ,((hf.sdiff (t := {x})).isClosed).isOpen_compl⟩, fun hx ↦ hx.2 rfl, ?_⟩
  exact fun y hy ne ↦ h y (fun he ↦ hy ⟨he,ne⟩)

namespace HasDiscreteStalkSupport

variable (h : HasDiscreteStalkSupport A)
include h

theorem exists_section (z : ∀ x, moduleStalk A x) :
    ∃ s : A.val.obj (op (⊤ : Opens M)), ∀ x, moduleGerm A
      (show x ∈ (⊤ : Opens M) from trivial) s = z x := by
  choose V hx hd using h
  choose W i hw t ht using fun x ↦ exists_moduleGerm (z x) (hx x)
  have hv (x y : M) (hy : y ∈ W x) : moduleGerm A hy (t x) = z y := by
    by_cases he : y = x
    · subst y
      exact ht x
    exact (hd x y (i x hy) he).elim _ _
  have compat (x y : M) (P : Opens M) (a : P ≤ W x) (b : P ≤ W y) :
      rst A a (t x) = rst A b (t y) := by
    apply eq_of_moduleGerm_eq
    intro p hp
    rw [moduleGerm_res,moduleGerm_res,hv,hv]
  obtain ⟨s,hs⟩ := Cartan.rr_glue (additiveSheaf A) W (fun _ ↦ le_top)
    (fun x _ ↦ ⟨x,hw x⟩) t compat
  refine ⟨s, fun x ↦ ?_⟩
  refine (moduleGerm_res (A := A) (U := ⊤) le_top (hw x) s).symm.trans ?_
  exact (congrArg (moduleGerm A (hw x)) (hs x)).trans (ht x)

theorem isFlasque : TopCat.Sheaf.IsFlasque (additiveSheaf A) := by
  classical
  constructor
  intro U V i
  apply (AddCommGrpCat.epi_iff_surjective _).2
  intro s
  let z (x : M) : moduleStalk A x := if hx : x ∈ V.unop then moduleGerm A hx s else 0
  obtain ⟨t,ht⟩ := h.exists_section z
  refine ⟨rst A (show U.unop ≤ ⊤ from le_top) t, ?_⟩
  change rst A i.unop.le (rst A le_top t) = s
  apply eq_of_moduleGerm_eq
  intro x hx
  rw [moduleGerm_res,moduleGerm_res,ht]
  exact dite_eq_left hx

theorem subsingleton_moduleCohomology (q : ℕ) :
    Subsingleton (moduleCohomology A (q + 1)) :=
  Oka.Cartan.flasque_acyclic q h.isFlasque

theorem moduleEulerChar_eq :
    moduleEulerChar A = (finrank ℂ (moduleCohomology A 0) : ℤ) := by
  rw [moduleEulerChar_eq_sum (n := 1)]
  · simp
  rintro (_|q) hq
  · omega
  exact h.subsingleton_moduleCohomology q

end HasDiscreteStalkSupport

end ComplexGeometry
