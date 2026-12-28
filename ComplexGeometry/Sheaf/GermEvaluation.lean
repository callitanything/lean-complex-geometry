module

public import Oka.LocalImage

/-!
# Evaluating a quotient section by local representatives
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Transfer

namespace ComplexGeometry

namespace DirectImage

variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
  {A B : SheafOfModules.{0} S} {G : Type} [AddCommGroup G] {b : Y}
  {D V : Opens Y}

/-- An additive function of a section near a fixed point, invariant under shrinking. -/
structure GermEvaluation (A : SheafOfModules.{0} S) (b : Y) (G : Type) [AddCommGroup G] where
  app : ∀ {D : Opens Y}, b ∈ D → Sec A D →+ G
  res : ∀ {D V : Opens Y} (i : V ≤ D) (hv : b ∈ V) (x : Sec A D),
    app hv (rst A i x) = app (i hv) x

namespace GermEvaluation

set_option backward.isDefEq.respectTransparency false

variable (e : GermEvaluation A b G) (π : A ⟶ B)

/-- The value of a quotient section computed from a local representative. -/
def Represents (x : Sec B D) (z : G) : Prop :=
  ∃ (V : Opens Y) (i : V ≤ D) (hv : b ∈ V) (y : Sec A V),
    action π V y = rst B i x ∧ e.app hv y = z

theorem represents_exists (hπ : Epi π) (hb : b ∈ D) (x : Sec B D) :
    ∃ z, e.Represents π x z := by
  obtain ⟨V, i, hv, y, hy⟩ := epi_lifts π hπ D x b hb
  exact ⟨e.app hv y, V, i, hv, y, hy, rfl⟩

theorem represents_action (hb : b ∈ D) (x : Sec A D) :
    e.Represents π (action π D x) (e.app hb x) := by
  exact ⟨D, le_rfl, hb, x, (rst_id B _).symm, rfl⟩

theorem represents_of_res (i : V ≤ D) {x : Sec B D} {z : G}
    (h : e.Represents π (rst B i x) z) : e.Represents π x z := by
  obtain ⟨W, j, hw, y, hy, hz⟩ := h
  exact ⟨W, j.trans i, hw, y, by simpa only [rst_rst] using hy, hz⟩

theorem represents_add {x y : Sec B D} {u v : G}
    (hx : e.Represents π x u) (hy : e.Represents π y v) : e.Represents π (x + y) (u + v) := by
  obtain ⟨V, i, hv, a, ha, hu⟩ := hx
  obtain ⟨W, j, hw, c, hc, hv'⟩ := hy
  refine ⟨V ⊓ W, inf_le_left.trans i, ⟨hv, hw⟩,
    rst A inf_le_left a + rst A inf_le_right c, ?_, ?_⟩
  · rw [map_add, action_res, action_res, ha, hc, rst_rst, rst_rst]
    unfold rst Oka.SiteSections.res
    rw [map_add]
  · rw [map_add, e.res, e.res, hu, hv']

/-- A local test for independence of the representative. -/
def KillsKernel : Prop :=
  ∀ {V : Opens Y} (hv : b ∈ V) (y : Sec A V), action π V y = 0 → e.app hv y = 0

theorem represents_unique (hk : e.KillsKernel π) {x : Sec B D} {u v : G}
    (hu : e.Represents π x u) (hv : e.Represents π x v) : u = v := by
  obtain ⟨V, i, hV, a, ha, hu⟩ := hu
  obtain ⟨W, j, hW, c, hc, hv'⟩ := hv
  have hz : action π (V ⊓ W) (rst A inf_le_left a - rst A inf_le_right c) = 0 := by
    rw [map_sub, action_res, action_res, ha, hc, rst_rst, rst_rst, sub_self]
  have hh := hk (V := V ⊓ W) (show b ∈ V ⊓ W from ⟨hV, hW⟩) _ hz
  rw [map_sub, e.res, e.res, hu, hv', sub_eq_zero] at hh
  exact hh

end GermEvaluation

end DirectImage

end ComplexGeometry
