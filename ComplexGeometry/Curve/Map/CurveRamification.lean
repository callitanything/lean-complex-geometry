module

public import ComplexGeometry.Curve.Chart.CurveParameter
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Ramification and changing a local coordinate on a curve

The ramification index is infinite for the germ of a constant map.
The chain rule for orders also covers that case.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B]
  {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C]
  [IsManifold 𝓘(ℂ) ∞ C] {p : B → C} {b : B}

/-- Multiplicity of a map of curves, including locally constant maps. -/
def ramificationIndexAt (p : B → C) (b : B) : ℕ∞ :=
  curveOrderAt (curveParameter (p b) ∘ p) b

theorem curveOrderAt_comp {g : C → ℂ}
    (hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g (p b)) (hp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ p b) :
    curveOrderAt (g ∘ p) b = curveOrderAt g (p b) * ramificationIndexAt p b := by
  have hpar : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (curveParameter (p b) ∘ p) b :=
    (contMDiffAt_curveParameter (p b)).comp b hp
  have hne : ramificationIndexAt p b ≠ 0 := by
    intro h
    have hh := (curveOrderAt_eq_zero hpar).mp h
    exact hh (curveParameter_self (p b))
  by_cases ht : curveOrderAt g (p b) = ⊤
  · have hzero := curveOrderAt_eq_top.mp ht
    have hz : ∀ᶠ z in 𝓝 b, (g ∘ p) z = 0 := hp.continuousAt.eventually hzero
    rw [curveOrderAt_eq_top.mpr hz, ht, ENat.top_mul hne]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp ht
    obtain ⟨u, hu, hu0, he⟩ := (curveOrderAt_eq_natCast hg).mp hn.symm
    have he' := hp.continuousAt.eventually he
    have heq : (g ∘ p) =ᶠ[𝓝 b] (fun z ↦ (curveParameter (p b) (p z)) ^ n * u (p z)) := he'
    have hh := curveOrderAt_congr heq
    have hu' := hu.comp b hp
    have hpow : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z ↦ (curveParameter (p b) ∘ p) z ^ n) b :=
      (contDiff_id.pow n).contMDiff.contMDiffAt.comp b hpar
    change curveOrderAt (g ∘ p) b = curveOrderAt (fun z ↦ ((curveParameter (p b) ∘ p) z) ^ n * (u ∘ p) z) b at hh
    rw [curveOrderAt_mul hpow hu', curveOrderAt_pow hpar,
      (curveOrderAt_eq_zero hu').mpr hu0] at hh
    simpa [hn, ramificationIndexAt, mul_comm] using hh

theorem ramificationIndexAt_eq_one_of_leftInverse {q : C → B}
    (hp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ p b) (hq : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ q (p b))
    (hi : ∀ᶠ x in 𝓝 b, q (p x) = x) : ramificationIndexAt p b = 1 := by
  have hqb : q (p b) = b := hi.self_of_nhds
  have hq0 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (curveParameter b) (q (p b)) := by
    simpa only [hqb] using contMDiffAt_curveParameter b
  have hqpar : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (curveParameter b ∘ q) (p b) := hq0.comp (p b) hq
  have hcomp := curveOrderAt_comp (g := curveParameter b ∘ q) hqpar hp
  have heq : (curveParameter b ∘ q ∘ p) =ᶠ[𝓝 b] curveParameter b :=
    hi.mono (fun x hx ↦ congrArg (curveParameter b) hx)
  have hc := curveOrderAt_congr heq
  have hmul : ramificationIndexAt q (p b) * ramificationIndexAt p b = 1 := by
    simpa only [ramificationIndexAt, hqb, curveOrderAt_curveParameter] using hcomp.symm.trans hc
  have hfinite : ramificationIndexAt p b ≠ ⊤ := by
    intro ht
    by_cases hz : ramificationIndexAt q (p b) = 0
    · simp [hz] at hmul
    · rw [ht, ENat.mul_top hz] at hmul
      simp at hmul
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfinite
  have hh := congrArg ENat.toNat hmul
  rw [ENat.toNat_mul, ← hn] at hh
  have hd : n ∣ 1 := ⟨(ramificationIndexAt q (p b)).toNat, by simpa [mul_comm] using hh.symm⟩
  have hn1 : n = 1 := Nat.dvd_one.mp hd
  simpa [hn1] using hn.symm

theorem curveOrderAt_eq_of_coordinate {f : B → ℂ}
    (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f b) {u : B → ℂ} {v : ℂ → B}
    (hu : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ u b) (hv : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ v (u b))
    (hi : ∀ᶠ x in 𝓝 b, v (u x) = x) :
    curveOrderAt f b = analyticOrderAt (f ∘ v) (u b) := by
  have hu1 := ramificationIndexAt_eq_one_of_leftInverse hu hv hi
  have hvb : v (u b) = b := hi.self_of_nhds
  have hf0 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f (v (u b)) := by
    simpa only [hvb] using hf
  have hfv : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (f ∘ v) (u b) := hf0.comp (u b) hv
  have hcomp := curveOrderAt_comp (g := f ∘ v) hfv hu
  have heq : ((f ∘ v) ∘ u) =ᶠ[𝓝 b] f := hi.mono (fun x hx ↦ congrArg f hx)
  have he := curveOrderAt_congr heq
  have hh : curveOrderAt f b = curveOrderAt (f ∘ v) (u b) := by
    simpa [hu1] using he.symm.trans hcomp
  simpa only [curveOrderAt_model] using hh

end ComplexGeometry
