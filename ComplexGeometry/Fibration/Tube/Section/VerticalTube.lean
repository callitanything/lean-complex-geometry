module

public import ComplexGeometry.Divisor.Residual.ResidualGeneration
public import ComplexGeometry.Divisor.Residual.ResidualRestriction
public import ComplexGeometry.Fibration.Curve.CurveDescent

/-!
# Residual sections on inverse images of opens in a smooth curve

The direct image has the same generator on every open, including
disconnected opens and opens missing the distinguished point.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {t : HolomorphicFunction ℂ B} {b : B}
  [SecondCountableTopology M] (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))

include e ho hs hpr hconn

theorem bijective_smul_pullback_curve (ht : IsSingleParameter t b)
    (h : IsResidual (holomorphicPullback hp t) u) :
    Bijective (fun f : HolomorphicFunction ℂ B ↦ holomorphicPullback hp f • u) := by
  have hd : Dense {x | t (p x) ≠ 0} := ht.dense.preimage ho
  exact bijective_smul_pullback_of_residual hp
    (bijective_holomorphicPullback_curve e hp ho hs hpr hconn) ht hd h

theorem bijective_smul_pullback_tube (ht : IsSingleParameter t b)
    (h : IsResidual (holomorphicPullback hp t) u) (U : Opens B) :
    Bijective (fun f : HolomorphicFunction ℂ U ↦
      holomorphicPullback (contMDiff_tubeProjection hp U) f •
        L.toOpen (fibreTube hp.continuous U) u) := by
  have hd : Dense {x | t (p x) ≠ 0} := ht.dense.preimage ho
  have hb := bijective_holomorphicPullback_tube e hp ho hs hpr hconn U
  by_cases hbu : b ∈ U
  · have ht' := ht.restrict hbu
    have hd' : Dense {x : fibreTube hp.continuous U | t (p x.val) ≠ 0} :=
      hd.preimage (fibreTube hp.continuous U).isOpen.isOpenEmbedding_subtypeVal.isOpenMap
    have hres := h.toOpen hd (U := fibreTube hp.continuous U) (by
      intro x hx
      change t (p x) = 0 at hx
      change p x ∈ U
      rw [ht.unique (p x) hx]
      exact hbu)
    exact bijective_smul_pullback_of_residual (contMDiff_tubeProjection hp U) hb ht' hd' hres
  · apply bijective_smul_pullback_of_frame (contMDiff_tubeProjection hp U) hb
    intro x
    apply h.ne_zero
    change t (p x.val) ≠ 0
    intro hz
    exact hbu (ht.unique (p x.val) hz ▸ x.property)

end ComplexGeometry.LineCocycle
