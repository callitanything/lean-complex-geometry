module

public import Oka.GrauertCover

/-!
# Solving a resolution on smaller opens
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite
open Oka Oka.AnalyticSheaf Oka.Grauert Oka.Transfer Oka.Grauert.Resolution

variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
  {A : SheafOfModules.{0} R} (J : InjectiveResolution A)
  {U V W P Q : Opens X} {n : ℕ}

/-- A solution exists after restriction to a prescribed smaller open. -/
def ExactAfter (i : V ≤ U) (n : ℕ) : Prop :=
  ∀ x : Sec (term J (n+1)) U, action (d J (n+1)) U x = 0 →
    ∃ y : Sec (term J n) V, action (d J n) V y = rst _ i x

variable {J}

theorem exactAfter_refl (h : ExactOn J U n) : ExactAfter J (le_refl U) n := by
  intro x hx
  rw [rst_id]
  exact h x hx

theorem ExactAfter.mono {i : V ≤ U} (h : ExactAfter J i n) (k : W ≤ V) (j : U ≤ P) :
    ExactAfter J ((k.trans i).trans j) n := by
  intro x hx
  obtain ⟨y,hy⟩ := h (rst _ j x) (by rw [action_res,hx,rst_zero])
  refine ⟨rst _ k y,?_⟩
  rw [action_res,hy,rst_rst,rst_rst]

/-- A section on the overlap splits as a difference on the smaller pair. -/
def SplitsOnSmallerPair (A : SheafOfModules.{0} R) (i : P ≤ U) (j : Q ≤ V) : Prop :=
  ∀ s : Sec A (U ⊓ V), ∃ (u : Sec A P) (v : Sec A Q),
    rst _ (inf_le_inf i j) s = rst _ (inf_le_left (b := Q)) u - rst _ inf_le_right v

theorem moduleRestrict_sub (i : V ≤ U) (s t : Sec A U) :
    rst _ i (s - t) = rst _ i s - rst _ i t := by
  unfold rst SiteSections.res
  rw [map_sub]
  rfl

end ComplexGeometry
