module

import ComplexGeometry.LineBundle.Root.Cover.Cohomology
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.LineBundle.Cohomology.Basic
public import ComplexGeometry.LineBundle.Root.Local

/-!
# Cohomology of each power as a summand of the structure sheaf on a root cover
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.Root

open Module

variable {E ι : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  {L : LineCocycle E X ι} {n : ℕ}
  (s : (L.power n).sections) (hn : 0 < n) (hs : ∀ x, s.val x ≠ 0)


/-- The choice of a frame fixes the covering. The exponent can be any
integer, and the covering need not be connected. -/
theorem exists_cohomology_retraction (m : ℤ) (q : ℕ) :
    ∃ (j : (L.power m).cohomology q →ₗ[ℂ] holomorphicCohomology E (L.Root s hn hs) q)
      (p : holomorphicCohomology E (L.Root s hn hs) q →ₗ[ℂ] (L.power m).cohomology q),
      LeftInverse p j := by
  have hd := (L.isTrivial_natPower_iff n).mp ⟨s,hs⟩
  have hne := Int.natCast_pos.mpr hn
  have h₀ := Int.emod_nonneg (-m) hne.ne'
  have hl := Int.emod_lt_of_pos (-m) hne
  let i : Fin n := ⟨(-m % (n : ℤ)).toNat,by omega⟩
  have hi : (i.val : ℤ) = -m % (n : ℤ) := Int.toNat_of_nonneg h₀
  have hp : L.picardClass ^ (-m % (n : ℤ)) = L.picardClass ^ (-m) := by
    rw [eq_comm, ← zpow_mod_orderOf, ← Int.emod_emod_of_dvd (-m)
      (Int.natCast_dvd_natCast.2 hd), zpow_mod_orderOf]
  obtain ⟨e⟩ := ((L.power m).picardClass_eq_iff (L.power (-(i.val : ℤ)))).mp (by
    rw [picardClass_power, picardClass_power,hi,zpow_neg,hp,zpow_neg,inv_inv])
  let f := moduleCohomologyEquiv q e.moduleIso
  let g := (cohomologyEquiv (s := s) (hn := hn) (hs := hs) q).symm.trans
    (moduleCohomologyEquiv q (trivialModuleIso E (L.Root s hn hs)))
  let c := LinearMap.single ℂ (fun t : Fin n ↦ (L.power (-(t.val : ℤ))).cohomology q) i
  refine ⟨g.toLinearMap.comp (c.comp f.toLinearMap),
    f.symm.toLinearMap.comp ((LinearMap.proj i).comp g.symm.toLinearMap),fun x ↦ ?_⟩
  simp [c]

theorem nontrivial_of_line_cohomology (q : ℕ) (h : Nontrivial (L.cohomology q)) :
    Nontrivial (holomorphicCohomology E (L.Root s hn hs) q) := by
  obtain ⟨j,p,hpj⟩ := exists_cohomology_retraction s hn hs 1 q
  have : Nontrivial ((L.power 1).cohomology q) := by rwa [L.power_one]
  exact hpj.injective.nontrivial

end ComplexGeometry.LineCocycle.Root
