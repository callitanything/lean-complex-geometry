module

import ComplexGeometry.Curve.Divisor.Section.MeromorphicFrameIso
public import ComplexGeometry.Curve.Divisor.WeilComparison
public import ComplexGeometry.Curve.Degree.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Basic
import TauCeti.Analysis.Complex.RiemannSurface.Meromorphic
public import ComplexGeometry.Curve.Divisor.Section.MeromorphicFrame
import ComplexGeometry.Curve.RiemannRoch.DivisorIndex

/-!
# Pullback of a meromorphic frame and degree on compact curves

Along a finite map the divisor coefficients acquire the local
multiplicities of the map. For a constant map the pullback line is
trivial, in agreement with degree zero.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

theorem isTrivial_pullback_of_constant {E F X Y ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace F Y]
    (L : LineCocycle F Y ι) {p : X → Y} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ p)
    {y : Y} (h : ∀ x, p x = y) : (L.pullback hp).IsTrivial := by
  refine ⟨⟨1, ?_⟩, ?_⟩
  · apply (L.pullback hp).mem_sections_iff_at_index.mpr
    intro x
    have he : (L.pullback hp).coeff (1 : X → ℂ) ((L.pullback hp).indexAt x) = 1 := by
      funext z
      change L.factor (L.indexAt (p z)) (L.indexAt (p x)) (p z) * 1 = 1
      rw [h z, h x, L.self _ _ (L.mem_domain y), one_mul]
    rw [he]
    exact contMDiffAt_const
  · intro x
    exact one_ne_zero

open CurveDivisor TauCeti.RiemannSurface

variable {B C ι : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [CompactSpace B] [CompactSpace C]

theorem HasMeromorphicDivisor.pullback {L : LineCocycle ℂ C ι} {s : C → ℂ}
    {D : Function.locallyFinsupp C ℤ} (h : L.HasMeromorphicDivisor s D)
    (p : FiniteHolomorphicMap B C) (hp : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ p) :
    (L.pullback hp).HasMeromorphicDivisor (s ∘ p)
      (toWeil.symm (divisorPullback p (toWeil D))) := by
  let : T1Space B := ChartedSpace.t1Space ℂ B
  let : T1Space C := ChartedSpace.t1Space ℂ C
  intro x
  let F := L.coeff s (L.indexAt (p x))
  have hmer : TauCeti.RiemannSurface.MeromorphicAt F (p x) := by
    simpa only [CurveMeromorphicAt, TauCeti.RiemannSurface.meromorphicAt_def, F] using (h (p x)).1
  have hdiff : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p y :=
    Filter.Eventually.of_forall p.holomorphic
  have hm := hmer.comp hdiff
  have ho := meromorphicOrderAt_comp hmer hdiff (p.not_eventuallyConst x)
  have hord : TauCeti.RiemannSurface.meromorphicOrderAt F (p x) = (D (p x) : WithTop ℤ) := by
    simpa only [curveMeromorphicOrderAt, TauCeti.RiemannSurface.meromorphicOrderAt_def, F] using (h (p x)).2
  have hcoef : toWeil.symm (divisorPullback p (toWeil D)) x =
      (localMultiplicity p x : ℤ) * D (p x) := by
    change TauCeti.AlgebraicGeometry.WeilDivisor.coeff (divisorPullback p (toWeil D)) x = _
    rw [coeff_divisorPullback]
    rfl
  change CurveMeromorphicAt (F ∘ p) x ∧
    curveMeromorphicOrderAt (F ∘ p) x = _
  constructor
  · simpa only [CurveMeromorphicAt, TauCeti.RiemannSurface.meromorphicAt_def] using hm
  · rw [hcoef]
    have hh : TauCeti.RiemannSurface.meromorphicOrderAt (F ∘ p) x =
        (((localMultiplicity p x : ℤ) * D (p x) : ℤ) : WithTop ℤ) := by
      rw [ho, hord]
      simp [mul_comm]
    simpa only [curveMeromorphicOrderAt, TauCeti.RiemannSurface.meromorphicOrderAt_def] using hh

theorem degree_pullback {B C : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C] [CompactSpace B] [CompactSpace C]
    [T2Space B] [T2Space C] [ConnectedSpace B] [ConnectedSpace C]
    (L : LineCocycle ℂ C ι) {p : B → C} (hp : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ p) :
    (L.pullback hp).degree = (TauCeti.RiemannSurface.degree p : ℤ) * L.degree := by
  classical
  by_cases hn : ∃ x y, p x ≠ p y
  · let q := FiniteHolomorphicMap.ofMDifferentiable (hp.mdifferentiable (by simp)) hn
    have hq : (q : B → C) = p := FiniteHolomorphicMap.coe_ofMDifferentiable _ _
    obtain ⟨D, hD⟩ := L.exists_divisor
    obtain ⟨s, hs⟩ := (hasMeromorphicDivisor_iff_picardClass (L := L) (D := D)).mpr hD
    have hpb := hs.pullback q (by simpa only [hq] using hp)
    have hc := (hasMeromorphicDivisor_iff_picardClass
      (L := L.pullback hp) (D := toWeil.symm (divisorPullback q (toWeil D)))).mp ⟨s ∘ p, by simpa only [hq] using hpb⟩
    calc
      (L.pullback hp).degree = (CurveDivisor.line (toWeil.symm (divisorPullback q (toWeil D)))).degree :=
        (degree_eq_of_picardClass hc).symm
      _ = CurveDivisor.degree (toWeil.symm (divisorPullback q (toWeil D))) := degree_divisor _
      _ = TauCeti.AlgebraicGeometry.WeilDivisor.degree (divisorPullback q (toWeil D)) := by
        rw [← degree_toWeil, toWeil.apply_symm_apply]
      _ = (TauCeti.RiemannSurface.degree p : ℤ) * CurveDivisor.degree D := by
        simpa only [degree_toWeil, hq] using degree_divisorPullback q (toWeil D)
      _ = (TauCeti.RiemannSurface.degree p : ℤ) * L.degree := by
        rw [← degree_divisor D, degree_eq_of_picardClass hD]
  · push Not at hn
    obtain ⟨x⟩ := (inferInstance : Nonempty B)
    have hpconst : p = fun _ ↦ p x := funext (fun y ↦ hn y x)
    have ht := isTrivial_pullback_of_constant L hp (fun y ↦ hn y x)
    rw [ht.degree_eq_zero, hpconst, degree_const]
    simp

end ComplexGeometry.LineCocycle
