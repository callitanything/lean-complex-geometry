module

public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame

/-!
# Sections supported at a point
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V : Opens X} {x : X}

/-- There is no nonzero global section supported at a single point. -/
def HasNoPointSections (N : SheafOfModules.{0} (holomorphicStructureSheaf E X)) : Prop :=
  ∀ (x : X) (s : onOpen N ⊤),
    (∀ V : Opens X, x ∉ V → restrict N (show V ≤ ⊤ from le_top) s = 0) → s = 0

/-- A section supported at the point extends by zero. -/
theorem HasNoPointSections.eq_zero [T1Space X] (h : HasNoPointSections N)
    (hx : x ∈ U) (s : onOpen N U)
    (hs : ∀ (V : Opens X) (e : V ≤ U), x ∉ V → restrict N e s = 0) :
    s = 0 := by
  classical
  let W : Opens X := ⟨{x}ᶜ, isOpen_compl_singleton⟩
  let D : Bool → Opens X := fun b ↦ if b then U else W
  have hD : ∀ b, D b ≤ (⊤ : Opens X) := fun _ ↦ le_top
  have hc : (⊤ : Opens X) ≤ iSup D := by
    intro y _
    rw [Opens.mem_iSup]
    by_cases hy : y = x
    · subst y
      exact ⟨true, hx⟩
    · exact ⟨false, hy⟩
  let t : ∀ b, onOpen N (D b) := fun b ↦
    if hb : b = true then hb ▸ s else 0
  have ht : ∀ i j, restrict N (inf_le_left : D i ⊓ D j ≤ D i) (t i) =
      restrict N (inf_le_right : D i ⊓ D j ≤ D j) (t j) := by
    intro i j
    cases i <;> cases j
    · simp [D, t]
    · have hz := hs (W ⊓ U) inf_le_right (by simp [W])
      simpa [D, t] using hz.symm
    · have hz := hs (U ⊓ W) inf_le_left (by simp [W])
      simpa [D, t] using hz
    · simp [D, t]
  obtain ⟨z, hz, _⟩ := existsUnique_gluing N D hD hc t ht
  have hzU : restrict N (show U ≤ ⊤ from le_top) z = s := hz true
  have hzW : restrict N (show W ≤ ⊤ from le_top) z = 0 := hz false
  have hzs : ∀ V : Opens X, x ∉ V → restrict N (show V ≤ ⊤ from le_top) z = 0 := by
    intro V hxV
    have e : V ≤ W := fun y hy ↦ by
      change y ≠ x
      intro he
      subst y
      exact hxV hy
    rw [← restrict_restrict N e (show W ≤ ⊤ from le_top) z, hzW, map_zero]
  have : z = 0 := h x z hzs
  rw [this, map_zero] at hzU
  exact hzU.symm

end HolomorphicModule

end ComplexGeometry
