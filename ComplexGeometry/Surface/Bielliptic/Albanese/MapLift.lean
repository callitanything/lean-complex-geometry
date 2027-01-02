module

import ComplexGeometry.Torus.MapLift
public import ComplexGeometry.Surface.Bielliptic.Presentation.Quotient
public import ComplexGeometry.Surface.EllipticBundle.Period.BundlePeriods
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import ComplexGeometry.Surface.Bielliptic.Group.Deck
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Every holomorphic torus-valued map on a bi-elliptic surface has horizontal affine lift
-/

public section

open Function Set Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

namespace BiellipticData.IsPresentation

variable {n m : ℕ} {d : BiellipticData n m} {E Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
  {π : d.Product → Y} (h : d.IsPresentation E π)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (K : Submodule ℤ F) [DiscreteTopology K]

include h

omit [FiniteDimensional ℂ F] in
theorem vanishes_vertical
    {A : (ℂ × ℂ) →L[ℂ] F} {b : F} {f : Y → AddAction.orbitRel.Quotient K F}
    (he : ∀ x, f (π (d.project x)) = translationProjection K (A x + b)) (w : ℂ) :
    A (0, w) = 0 := by
  have hmem (w : ℂ) : (A (d.transform 1 0 (0, w)) + b) - (A (0, w) + b) ∈ K := by
    apply (translationProjection_eq_iff K).mp
    rw [← he (d.transform 1 0 (0, w)), ← he (0, w)]
    exact congrArg f (by simpa using h.proj_transform 1 0 0 (0, w))
  let k : ℂ → K := fun w ↦ ⟨(A (d.transform 1 0 (0, w)) + b) - (A (0, w) + b), hmem w⟩
  have hk : Continuous k := by
    apply Continuous.subtype_mk
    unfold BiellipticData.transform
    fun_prop
  have hconn : IsPreconnected (k '' univ) := isPreconnected_univ.image k hk.continuousOn
  have hconst : k w = k 0 := hconn.subsingleton ⟨w, mem_univ _, rfl⟩ ⟨0, mem_univ _, rfl⟩
  have hh := congrArg Subtype.val hconst
  change (A (d.transform 1 0 (0, w)) + b) - (A (0, w) + b) =
    (A (d.transform 1 0 (0, 0)) + b) - (A (0, 0) + b) at hh
  simp [BiellipticData.transform] at hh
  have heq : A (0, d.c * w) = A (0, w) := by
    have hadd : (d.b, d.c * w) = (d.b, 0) + (0, d.c * w) := by ext <;> simp
    rw [hadd, map_add] at hh
    have hz0 : A (0, 0) = 0 := map_zero A
    rw [hz0] at hh
    have hh' := congrArg (fun v : F ↦ v - A (d.b, 0)) hh
    have hh'' : A (0, d.c * w) - A (0, w) = 0 := by
      convert hh' using 1 <;> abel
    exact sub_eq_zero.mp hh''
  have hscale : d.c • A (0, w) = A (0, w) := by
    have hpair : d.c • ((0, w) : ℂ × ℂ) = (0, d.c * w) := by
      ext <;> simp [smul_eq_mul]
    rw [← hpair, map_smul] at heq
    exact heq
  have hc : d.c - 1 ≠ 0 := sub_ne_zero.mpr (d.primitive.ne_one d.nontrivial)
  have hz : (d.c - 1) • A (0, w) = 0 := by
    rw [sub_smul, one_smul, hscale, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left hc

theorem exists_horizontal_lift {f : Y → AddAction.orbitRel.Quotient K F}
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) :
    ∃ (A : ℂ →L[ℂ] F) (b : F),
      (∀ v ∈ horizontalPeriods (π ∘ d.project), A v ∈ K) ∧
      ∀ x, f (π (d.project x)) = translationProjection K (A x.1 + b) := by
  obtain ⟨A, b, hA, he⟩ := exists_affine_torus_lift d.lattice K (hf.comp h.localDiffeomorph.contMDiff)
  let B : ℂ →L[ℂ] F := A.comp (ContinuousLinearMap.inl ℂ ℂ ℂ)
  have hv (w : ℂ) : A (0, w) = 0 := h.vanishes_vertical K he w
  have hsplit (x : ℂ × ℂ) : A x = B x.1 := by
    have hx : x = (x.1, 0) + (0, x.2) := by ext <;> simp
    rw [hx, map_add, hv, add_zero]
    simp [B]
  refine ⟨B, b, ?_, ?_⟩
  · intro v hvL
    obtain ⟨w, hw⟩ := exists_shift_of_mem_horizontalPeriods hvL
    have hh : translationProjection K (A (v, w) + b) = translationProjection K (A 0 + b) := by
      rw [← he (v, w), ← he 0]
      exact congrArg f hw
    have hm := (translationProjection_eq_iff K).mp hh
    simpa [hsplit] using hm
  · intro x
    have hh := he x
    change f (π (d.project x)) = translationProjection K (A x + b) at hh
    rw [hsplit] at hh
    exact hh

end BiellipticData.IsPresentation

end ComplexGeometry
