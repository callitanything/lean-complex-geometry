module

import ComplexGeometry.Analysis.ZeroSet.DirectionGerm
public import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import SeveralComplexVariables.AnalyticGerm

/-!
# Reducedness near the center of a prime germ

One directional derivative detects the absence of repeated local factors.
A prime germ can split at a nearby point and can become a unit.
-/

public section

open Filter Set SeveralComplexVariables SeveralComplexVariables.AnalyticGerm
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {f : E → ℂ}

theorem dvd_fderiv_of_sq_dvd (hf : AnalyticAt ℂ f x) {s : AnalyticGerm ℂ x}
    (hs : s * s ∣ ofAnalyticAt f hf) (v : E)
    (hd : AnalyticAt ℂ (fun y ↦ fderiv ℂ f y v) x) :
    s ∣ ofAnalyticAt (fun y ↦ fderiv ℂ f y v) hd := by
  obtain ⟨t, ht⟩ := hs
  obtain ⟨a, ha, rfl⟩ := exists_rep s
  obtain ⟨b, hb, rfl⟩ := exists_rep t
  have he : f =ᶠ[𝓝 x] (fun y ↦ a y * a y * b y) := by
    change f =ᶠ[𝓝 x] (a * a * b)
    apply ofAnalyticAt_eq_iff.mp
    simpa only [← ofAnalyticAt_mul] using ht
  have hak : AnalyticAt ℂ (fun y ↦ fderiv ℂ a y v) x :=
    ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp ha.fderiv
  have hbk : AnalyticAt ℂ (fun y ↦ fderiv ℂ b y v) x :=
    ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hb.fderiv
  let q : E → ℂ := fun y ↦
    (fderiv ℂ a y v + fderiv ℂ a y v) * b y + a y * fderiv ℂ b y v
  have hq : AnalyticAt ℂ q x := ((hak.add hak).mul hb).add (ha.mul hbk)
  change f =ᶠ[𝓝 x] (a * a * b) at he
  have hk : (fun y ↦ fderiv ℂ f y v) =ᶠ[𝓝 x] (fun y ↦ a y * q y) := by
    filter_upwards [eventually_eventuallyEq_nhds.mpr he, ha.eventually_analyticAt, hb.eventually_analyticAt]
      with y hy hay hby
    have hder := ((hay.differentiableAt.hasFDerivAt.mul hay.differentiableAt.hasFDerivAt).mul
      hby.differentiableAt.hasFDerivAt).fderiv
    rw [hy.fderiv_eq, hder]
    change (a y * a y) * fderiv ℂ b y v + b y *
      (a y * fderiv ℂ a y v + a y * fderiv ℂ a y v) = _
    dsimp [q]
    ring
  refine ⟨ofAnalyticAt q hq, ?_⟩
  rw [← ofAnalyticAt_mul]
  exact ofAnalyticAt_eq_iff.mpr hk

theorem exists_direction_isRelPrime (hf : AnalyticAt ℂ f x) (hp : Prime (ofAnalyticAt f hf)) :
    ∃ (v : E) (hd : AnalyticAt ℂ (fun y ↦ fderiv ℂ f y v) x),
      IsRelPrime (ofAnalyticAt f hf) (ofAnalyticAt (fun y ↦ fderiv ℂ f y v) hd) := by
  have hzero : f x = 0 := by
    by_contra h
    apply hp.not_isUnit
    apply (SeveralComplexVariables.AnalyticGerm.isUnit_iff _).mpr
    simpa using h
  obtain ⟨v, hd, hn⟩ := exists_direction_not_dvd hf hzero hp.ne_zero
  exact ⟨v, hd, hp.irreducible.isRelPrime_iff_not_dvd.mpr hn⟩

/-- A prime equation is reduced on some neighborhood. -/
theorem eventually_squarefree_of_prime [FiniteDimensional ℂ E]
    (hf : AnalyticAt ℂ f x) (hp : Prime (ofAnalyticAt f hf)) :
    ∀ᶠ y in 𝓝 x, ∃ hy : AnalyticAt ℂ f y, Squarefree (ofAnalyticAt f hy) := by
  obtain ⟨v, hd, hr⟩ := exists_direction_isRelPrime hf hp
  filter_upwards [eventually_isRelPrime_ofAnalyticAt hf hd hr] with y hy
  obtain ⟨hyf, hyd, hyr⟩ := hy
  refine ⟨hyf, ?_⟩
  intro s hs
  exact hyr (dvd_trans (dvd_mul_right s s) hs) (dvd_fderiv_of_sq_dvd hyf hs v hyd)

end ComplexGeometry
