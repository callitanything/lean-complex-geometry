module

public import Oka.GrauertCover
public import Oka.PointCohomology

/-!
# Higher vanishing on a space covered by two acyclic opens
-/

public section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Oka.Grauert.Serre Resolution
open scoped Topology

namespace ComplexGeometry

set_option backward.isDefEq.respectTransparency false

variable {Y : Type} [TopologicalSpace Y]
  {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
  {M : SheafOfModules.{0} R} {U V : Opens Y}

/-- Exactness on global sections of an injective resolution detects vanishing. -/
theorem subsingleton_of_exactOn_top (J : InjectiveResolution M) (n : ℕ)
    (h : ExactOn J ⊤ n) : Subsingleton ((under M).H (n + 1)) := by
  obtain ⟨φ, hφ, hzero, _⟩ := compute J (n + 1)
  have hb (z : Sec (syz J (n + 1)) ⊤) : Cech.Boundary J (n + 1) z := by
    have hz : action (d J (n + 1)) ⊤ (action (inc J (n + 1)) ⊤ z) = 0 := by
      exact action_null (inc_d J (n + 1)) z
    obtain ⟨y, hy⟩ := h (action (inc J (n + 1)) ⊤ z) hz
    refine ⟨y, ?_⟩
    apply Cech.inj (inc_mono J (n + 1)) ⊤
    rw [action_comp, proj_inc, hy]
  constructor
  intro x y
  obtain ⟨u, rfl⟩ := hφ x
  obtain ⟨v, rfl⟩ := hφ y
  rw [(hzero u).mpr (hb u), (hzero v).mpr (hb v)]

/-- Mayer–Vietoris above degree one for a two-open acyclic cover. -/
theorem subsingleton_of_acyclic_pair
    (hu : Grauert.Acyclic M U) (hv : Grauert.Acyclic M V)
    (hi : Grauert.Acyclic M (U ⊓ V)) (hc : U ⊔ V = ⊤) (n : ℕ) :
    Subsingleton ((under M).H (n + 2)) := by
  let J := injectiveResolution M
  apply subsingleton_of_exactOn_top J (n + 1)
  have hU : ExactOn J U (n + 1) := exactOn J (n + 1) (hu (n + 2) (by omega))
  have hV : ExactOn J V (n + 1) := exactOn J (n + 1) (hv (n + 2) (by omega))
  have hI : ExactOn J (U ⊓ V) n := exactOn J n (hi (n + 1) (by omega))
  simpa only [hc] using exact_union J hU hV hI

end ComplexGeometry
