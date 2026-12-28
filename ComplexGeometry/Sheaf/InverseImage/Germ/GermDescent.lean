module

public import ComplexGeometry.Sheaf.InverseImage.Germ.GermEvaluation

/-!
# Descending evaluation to a quotient sheaf
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Transfer

namespace ComplexGeometry

namespace DirectImage

namespace GermEvaluation

variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
  {A B : SheafOfModules.{0} S} {G : Type} [AddCommGroup G] {b : Y}
  {D : Opens Y}

variable (e : GermEvaluation A b G) (π : A ⟶ B) (hπ : Epi π) (hk : e.KillsKernel π)

include hπ hk in
theorem exists_descent :
    ∃ t : GermEvaluation B b G, ∀ {D : Opens Y} (h : b ∈ D) (s : Sec B D),
      e.Represents π s (t.app h s) := by
  classical
  let v (D : Opens Y) (hb : b ∈ D) (s : Sec B D) : G :=
    (e.represents_exists π hπ hb s).choose
  have hv (D : Opens Y) (hb : b ∈ D) (s : Sec B D) : e.Represents π s (v D hb s) :=
    (e.represents_exists π hπ hb s).choose_spec
  let t : GermEvaluation B b G := {
    app := fun {D} hb ↦ {
      toFun := v D hb
      map_zero' := by
        have hz : e.Represents π (0 : Sec B D) 0 := by
          simpa only [map_zero] using e.represents_action π hb (0 : Sec A D)
        exact e.represents_unique π hk (hv D hb 0) hz
      map_add' := by
        intro x y
        exact e.represents_unique π hk (hv D hb (x + y))
          (e.represents_add π (hv D hb x) (hv D hb y)) }
    res := by
      intro D V i hb x
      exact e.represents_unique π hk (e.represents_of_res π i (hv V hb (rst B i x)))
        (hv D (i hb) x) }
  exact ⟨t, fun hb s ↦ hv _ hb s⟩

/-- Descend evaluation to the quotient sheaf. -/
def descend : GermEvaluation B b G := (e.exists_descent π hπ hk).choose

theorem descend_action (hb : b ∈ D) (x : Sec A D) :
    (e.descend π hπ hk).app hb (action π D x) = e.app hb x := by
  exact e.represents_unique π hk ((e.exists_descent π hπ hk).choose_spec hb (action π D x))
    (e.represents_action π hb x)

end GermEvaluation

end DirectImage

end ComplexGeometry
