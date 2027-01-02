module

public import ComplexGeometry.Surface.Blowup.Transform.StrictTransform
import ComplexGeometry.Divisor.DefiningSection.DefiningDivision
import ComplexGeometry.Divisor.Multiplicity.MultiplicityPullback
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.ReduceModChar

/-!
# Contact formula for a strict transform along any lifted arc
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

open LineCocycle

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  {ι : Type*} {L : LineCocycle E X ι} (s : L.sections)
  (hs : L.multiplicityAt s a ≠ ⊤)

theorem orderAlong_strictTransform {c : ℂ → PointBlowup e a}
    (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ c 0) :
    L.orderAlong s (blowdown e a ∘ c) =
      (strictTransformLine e a s).orderAlong (strictTransform e a s hs) c +
      L.multiplicityAt s a * (exceptionalLine e a).orderAlong (exceptionalSection e a) c := by
  have h := (exists_quotient e a s hs).choose_spec.1
  have ht := orderAlong_mapSections (exists_quotient e a s hs).choose
    ((exceptionalLine e a).powSection (exceptionalSection e a) (L.multiplicityAt s a).toNat) hc
  rw [h, orderAlong_powSection _ _ hc, ENat.natCast_toNat hs] at ht
  exact ht

theorem multiplicityAt_strictTransform_of_ne {p : PointBlowup e a}
    (hp : blowdown e a p ≠ a) :
    (strictTransformLine e a s).multiplicityAt (strictTransform e a s hs) p =
      L.multiplicityAt s (blowdown e a p) := by
  have he (c : ℂ → PointBlowup e a) (h0 : c 0 = p)
      (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ c 0) :
      (L.pullback (contMDiff_blowdown e a)).orderAlong (totalTransform e a s) c =
        (strictTransformLine e a s).orderAlong (strictTransform e a s hs) c := by
    have ho : (exceptionalLine e a).orderAlong (exceptionalSection e a) c = 0 :=
      (orderAlong_eq_zero hc).mpr (h0.symm ▸ (exceptionalSection_zero_iff e a p).not.mpr hp)
    rw [totalTransform,orderAlong_pullback]
    simpa only [ho,mul_zero,add_zero] using orderAlong_strictTransform e a s hs hc
  rw [← multiplicityAt_pullback_of_localDiffeomorphAt (contMDiff_blowdown e a)
    s (isLocalDiffeomorphAt_blowdown e a hp)]
  apply le_antisymm
  · obtain ⟨c,h0,hc,ho⟩ := exists_orderAlong_eq_multiplicityAt (totalTransform e a s) p
    rw [← ho, he c h0 hc, ← h0]
    exact multiplicityAt_le_orderAlong _ hc
  · obtain ⟨c,h0,hc,ho⟩ := exists_orderAlong_eq_multiplicityAt (strictTransform e a s hs) p
    rw [← ho, ← he c h0 hc, ← h0]
    exact multiplicityAt_le_orderAlong _ hc

end PointBlowup

end ComplexGeometry
