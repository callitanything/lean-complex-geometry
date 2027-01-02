module

import ComplexGeometry.LineBundle.Section.Power.PowerRatio
public import ComplexGeometry.LineBundle.Section.Power.Root
import ComplexGeometry.Curve.Germ.VanishingOrderMap
import ComplexGeometry.Fibration.Curve.CurvePower
import ComplexGeometry.Fibration.Curve.CurveSurjection
public import ComplexGeometry.Curve.Germ.VanishingOrder
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Common factors in the multiplicities of two pulled-back sections

Take two sections of one line downstairs. A common root exponent
prime to the cardinal of first integral homology upstairs must divide
the order of the first section wherever the second one is nonzero.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}

variable (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)

variable [ConnectedSpace M] [T2Space M] [T2Space B]
  [Nontrivial B] (hs : Surjective p) (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
  {ι : Type*} {A : LineCocycle ℂ B ι} {u v : A.sections} {b : B} {m n : ℕ}

include hp hs hpr hconn

open LineCocycle

theorem dvd_vanishingOrder_of_common_root (hn : 0 < n)
    (hc : n.Coprime (Nat.card (FirstHomology M))) (hv : v.val b ≠ 0)
    (hu' : (A.pullback hp).HasSectionRoot (A.pullbackSections hp u) n)
    (hv' : (A.pullback hp).HasSectionRoot (A.pullbackSections hp v) n) :
    (n : ℕ∞) ∣ A.vanishingOrder u b := by
  unfold LineCocycle.HasSectionRoot at hu' hv'
  obtain ⟨L, s, e', he⟩ := hu'
  obtain ⟨K, t, f', hf⟩ := hv'
  obtain ⟨g, c, hc0, hg, heq⟩ := exists_ratio_of_common_power hn hc he hf
  let U : Set B := {z | v.val z ≠ 0}
  have hU : IsOpen U := A.isOpen_nonzero v
  have hb : b ∈ U := hv
  have hg' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ g (p ⁻¹' U) := by
    apply hg.mono
    intro x hx
    exact hx
  have hpow : (n : ℕ∞) ∣ curveOrderAt (fun z ↦ u.val z / v.val z) b := by
    apply dvd_curveOrderAt_of_power_pullback hp (isOpenMap_of_surjective_to_curve hp hs) hs hpr hconn hU hb
      (A.contMDiffAt_div u v hv) hg' c.contMDiff.contMDiffOn (fun x _ ↦ hc0 x)
    intro x hx
    exact heq x
  rwa [A.curveOrderAt_div u v hv] at hpow

/-- A simple zero of the first section away from the second zero locus is enough. -/
theorem coprime_of_section_roots [Subsingleton (FirstHomology M)]
    (hm : 0 < m) (hu : A.vanishingOrder u b = 1) (hv : v.val b ≠ 0)
    (hu' : (A.pullback hp).HasSectionRoot (A.pullbackSections hp u) m)
    (hv' : (A.pullback hp).HasSectionRoot (A.pullbackSections hp v) n) :
    m.Coprime n := by
  have hd : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
  have hc : (Nat.gcd m n).Coprime (Nat.card (FirstHomology M)) := by
    have hcard : Nat.card (FirstHomology M) = 1 := Nat.card_unique
    rw [hcard]
    exact Nat.coprime_one_right _
  have hdiv := dvd_vanishingOrder_of_common_root hp hs hpr hconn hd hc hv
    (hu'.of_dvd (Nat.gcd_dvd_left m n)) (hv'.of_dvd (Nat.gcd_dvd_right m n))
  exact Nat.coprime_iff_gcd_eq_one.mpr (eq_one_of_dvd_simple_order hdiv hu)

end ComplexGeometry
