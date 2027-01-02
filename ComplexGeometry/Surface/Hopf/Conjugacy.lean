module

import ComplexGeometry.Surface.Hopf.Generator
import ComplexGeometry.Manifold.PuncturedSpace.PuncturedEquivalence
public import ComplexGeometry.Fibration.PuncturedDisc.PuncturedRestriction
public import ComplexGeometry.Manifold.PuncturedSpace.PuncturedCharacter
public import Mathlib.Topology.Covering.Basic
import ComplexGeometry.Algebra.GroupExtension.Cyclic.CyclicOrientation
import ComplexGeometry.Surface.Hopf.Contraction

/-!
# Biholomorphisms of primary Hopf manifolds

Two primary quotients of the same punctured vector space are biholomorphic
exactly when the extended contracting generators are holomorphically
conjugate. Their Jacobian determinants at zero are equal in this case.
-/

public section

open Function Module Subgroup
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [CompactSpace Y] [T2Space Y]
  {p : {x : E // x ≠ 0} → X} {q : {x : E // x ≠ 0} → Y}
  (hc : IsCoveringMap p) (hs : Surjective p) (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p)
  (hc' : IsCoveringMap q) (hs' : Surjective q) (hq : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ q)
  (hd : 2 ≤ finrank ℂ E) {g : deck p} {k : deck q}
  (hg : zpowers g = ⊤) (hgn : ShrinksUnitBall (puncturedDeckExtension hp hd g))
  (hk : zpowers k = ⊤) (hkn : ShrinksUnitBall (puncturedDeckExtension hq hd k))

include hc hs hc' hs' hg hgn hk hkn in
theorem exists_primary_conjugacy (e : X ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ Y) :
    ∃ (F : E ≃ₜ E) (hf : Differentiable ℂ F) (hi : Differentiable ℂ F.symm) (hz : F 0 = 0),
      q ∘ restrictPunctured F hf hi hz = e ∘ p ∧
      F ∘ puncturedDeckExtension hp hd g = puncturedDeckExtension hq hd k ∘ F ∧
      jacobian (puncturedDeckExtension hp hd g) 0 = jacobian (puncturedDeckExtension hq hd k) 0 := by
  obtain ⟨F, i, hf, hi, hz, hbase, hconj⟩ := exists_punctured_deck_conjugacy hc hp hc' hs' hq hd e
  have hgen : zpowers (i g) = ⊤ := by
    change zpowers (i.toMonoidHom g) = ⊤
    rw [← MonoidHom.map_zpowers, hg, map_top_of_surjective _ i.surjective]
  have hneg : (puncturedDeckLog hq hd k).toAdd < 0 :=
    puncturedDeckLog_neg_of_contracts hq hd
      ((shrinksUnitBall_iff_contractsToZero_punctured_deck hc' hs' hq hd k).mp hkn)
  have hneg' : (puncturedDeckLog hq hd (i g)).toAdd < 0 := by
    change Real.log ‖(puncturedDeckCharacter hq hd (i g) : ℂ)‖ < 0
    rw [← (hconj g).2]
    exact puncturedDeckLog_neg_of_contracts hp hd
      ((shrinksUnitBall_iff_contractsToZero_punctured_deck hc hs hp hd g).mp hgn)
  have := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨k, hk⟩
  have hne : puncturedDeckLog hq hd k ≠ 1 :=
    fun h ↦ hneg.ne (congrArg Multiplicative.toAdd h)
  have he := (existsUnique_neg_generator _ ⟨k, hne⟩).unique ⟨hgen, hneg'⟩ ⟨hk, hneg⟩
  have h := hconj g
  rw [he] at h
  exact ⟨F, hf, hi, hz, hbase, h.1, congrArg Units.val h.2⟩

include hc hs hc' hs' hg hgn hk hkn in
theorem primary_biholomorphic_iff_conjugate :
    Nonempty (X ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ Y) ↔
      ∃ F : E ≃ₜ E, Differentiable ℂ F ∧ Differentiable ℂ F.symm ∧ F 0 = 0 ∧
        F ∘ puncturedDeckExtension hp hd g = puncturedDeckExtension hq hd k ∘ F := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨F, hf, hi, hz, _, h, _⟩ :=
      exists_primary_conjugacy hc hs hp hc' hs' hq hd hg hgn hk hkn e
    exact ⟨F, hf, hi, hz, h⟩
  rintro ⟨F, hf, hi, hz, he⟩
  have hg' : Surjective (fun n : ℤ ↦ g ^ n) :=
    fun a ↦ mem_zpowers_iff.mp (by rw [hg]; exact mem_top a)
  have hk' : Surjective (fun n : ℤ ↦ k ^ n) :=
    fun a ↦ mem_zpowers_iff.mp (by rw [hk]; exact mem_top a)
  have hh : SemiconjBy F (puncturedDeckExtension hp hd g) (puncturedDeckExtension hq hd k) :=
    Homeomorph.ext (congrFun he)
  have hpow (n : ℤ) : F ∘ puncturedDeckExtension hp hd (g ^ n) =
      puncturedDeckExtension hq hd (k ^ n) ∘ F := by
    rw [map_zpow, map_zpow]
    exact congrArg (fun T : E ≃ₜ E ↦ (T : E → E)) (hh.zpow_right n)
  obtain ⟨e, _⟩ := exists_diffeomorph_of_punctured_deck_conjugacy
    hc hs hp hc' hs' hq hd F hf hi hz hg' hk' hpow
  exact ⟨e⟩

end ComplexGeometry
