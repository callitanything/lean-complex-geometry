module

public import ComplexGeometry.Curve.Divisor.Section.EffectiveDivisor
public import ComplexGeometry.Curve.Divisor.Section.DivisorSections
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
public import ComplexGeometry.Manifold.Function.Basic

/-!
# The distinguished section of a divisor line on a tube

The exponent is measured on the base and the local parameter is
pulled back without taking a root.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CurveDivisor

open LineCocycle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {b : B}
  [T1Space B] (D : Function.locallyFinsupp B ℤ) (hD : 0 ≤ D)

theorem dense_pullback_canonicalSection (ho : IsOpenMap p) :
    Dense {x | ((line D).pullbackSections hp (canonicalSection D hD)).val x ≠ 0} := by
  apply (dense_regularSet D).preimage ho |>.mono
  intro x hx
  simp [LineCocycle.pullbackSections_apply, canonicalSection_apply, regularSet] at hx ⊢
  exact hx

omit [T1Space B] in
theorem exists_pullback_frame {U : Opens B} (hU : U ≤ domain D b)
    {t : HolomorphicFunction ℂ U} (ht : ∀ z : U, t z = curveParameter b z.val) :
    ∃ w : ((line D).pullback hp).sectionsOn (fiberTube hp.continuous U),
      (∀ x, w.val x ≠ 0) ∧
      ((line D).pullback hp).toOpen (fiberTube hp.continuous U)
        ((line D).pullbackSections hp (canonicalSection D hD)) =
        (holomorphicPullback (contMDiff_tubeProjection hp U) t ^ (D b).toNat) • w := by
  let Q := (line D).pullback hp
  have hQ : fiberTube hp.continuous U ≤ Q.domain b := by
    intro x hx
    exact hU hx
  refine ⟨Q.localFrame hQ, Q.localFrame_ne_zero hQ, ?_⟩
  apply Subtype.ext
  funext x
  have hc := coeff_distinguished D hD (show p x.val ∈ domain D b from hU x.property)
  have hb : p x.val ∈ (line D).domain b := hU x.property
  have hi := (line D).mem_domain (p x.val)
  have hn := (line D).factor_ne_zero hb hi
  have hinv := (line D).factor_inv hb hi
  change distinguished D (p x.val) =
    t (tubeProjection hp.continuous U x) ^ (D b).toNat *
      (line D).factor b ((line D).indexAt (p x.val)) (p x.val)
  rw [ht]
  change distinguished D (p x.val) =
    curveParameter b (p x.val) ^ (D b).toNat *
      (line D).factor b ((line D).indexAt (p x.val)) (p x.val)
  rw [← hc]
  change distinguished D (p x.val) =
    ((line D).factor ((line D).indexAt (p x.val)) b (p x.val) * distinguished D (p x.val)) *
      (line D).factor b ((line D).indexAt (p x.val)) (p x.val)
  rw [← hinv]
  field_simp

end ComplexGeometry.CurveDivisor
