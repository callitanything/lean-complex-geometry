module

import ComplexGeometry.Divisor.Equation.PowerDivisibility
import ComplexGeometry.Divisor.Multiplicity.MaximalDivision
import ComplexGeometry.LineBundle.Bundle
public import Mathlib.RingTheory.Artinian.Module
public import ComplexGeometry.LineBundle.Morphism.Divisibility
public import ComplexGeometry.LineBundle.Section.Ratio
import ComplexGeometry.Divisor.Arc.FiniteArc
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Intersection.Local.RepeatedIntersection
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A uniform bound on division by a section with a zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {s : L.sections} {t : K.sections}

private def multiples (s : L.sections) (K : LineCocycle E M κ) : Submodule ℂ K.sections where
  carrier := {t | DividesSection s t}
  zero_mem' := by
    refine ⟨0,Subtype.ext (funext fun x ↦ ?_)⟩
    exact zero_mul (s.val x)
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,Subtype.ext (funext fun x ↦ add_mul (a.val x) (b.val x) (s.val x))⟩
  smul_mem' := by
    rintro c _ ⟨a,rfl⟩
    exact ⟨c • a,Subtype.ext (funext fun x ↦ mul_assoc c (a.val x) (s.val x))⟩

/-- Fix the target line. For high powers even the choice of the
multiplier cannot produce a nonzero global section of that line. -/
theorem eventually_eq_zero_of_divides_powSection (hs : s ≠ 0)
    {x : M} (hx : s.val x = 0) (K : LineCocycle E M κ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : K.sections, DividesSection (L.powSection s n) t → t = 0 := by
  let F (n : ℕ) := multiples (L.powSection s n) K
  have hF : Antitone F := by
    intro n m h t ht
    have hd : Dense {x | (L.powSection s n).val x ≠ 0} :=
      (L.dense_nonzero hs).mono (fun _ hv ↦ pow_ne_zero n hv)
    refine DividesSection.trans (s := L.powSection s n) (t := L.powSection s m) ?_ ht
    rw [dividesSection_iff_dvd_sectionGerm hd]
    intro y
    rw [sectionGerm_powSection,sectionGerm_powSection]
    exact pow_dvd_pow _ h
  let := K.finiteDimensional_sections
  obtain ⟨N,hN⟩ := IsArtinian.monotone_stabilizes
    (⟨F,hF⟩ : ℕ →o (Submodule ℂ K.sections)ᵒᵈ)
  change ∀ m, N ≤ m → F N = F m at hN
  filter_upwards [eventually_ge_atTop N] with n hn
  intro t ht
  by_contra hne
  obtain ⟨c,hc₀,hc,hfin⟩ := exists_orderAlong_ne_top hne x
  obtain ⟨m,_,hm⟩ := exists_maximal_dividing_power s t hc (hc₀.symm ▸ hx) hfin
  apply (by omega : ¬ N + m + 1 ≤ m)
  apply hm
  change t ∈ F (N + m + 1)
  rw [← hN _ (by omega),hN n hn]
  exact ht

/-- A fixed line has no sections after subtracting a sufficiently
large multiple of any given nonempty effective divisor. -/
theorem eventually_finrank_homLine_pow_zero (hs : s ≠ 0)
    {x : M} (hx : s.val x = 0) (K : LineCocycle E M κ) :
    ∀ᶠ n : ℕ in atTop, finrank ℂ ((L.power n).homLine K).sections = 0 := by
  filter_upwards [eventually_eq_zero_of_divides_powSection hs hx K] with n hn
  by_contra he
  let := nontrivial_of_finrank_pos (Nat.pos_of_ne_zero he)
  obtain ⟨a,ha⟩ := exists_ne (0 : (L.power n).Hom K)
  have heq := Hom.mapSections_injective ha ((hn _ ⟨a,rfl⟩).trans (map_zero _).symm)
  obtain ⟨y,hy⟩ := (L.dense_nonzero hs).nonempty
  exact (pow_ne_zero n hy) (congrArg (fun v : (L.power n).sections ↦ v.val y) heq)

end ComplexGeometry.LineCocycle
