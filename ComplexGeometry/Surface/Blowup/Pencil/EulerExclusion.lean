module

import ComplexGeometry.Surface.Blowup.Pencil.PencilEuler
import ComplexGeometry.Surface.Blowup.Pencil.EulerFour
import ComplexGeometry.Surface.Anticanonical.Cubic
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Surface.Blowup.Pencil.Resolution
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import TauCeti.Geometry.Manifold.Morse.CWModel

/-!
# Compare the Euler characteristic of the pencil with its Betti numbers
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup.PencilResolution

open Module LineCocycle TauCeti

open scoped TauCeti.ComplexManifold
open Singular

open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  {e : E ≃L[ℂ] ℂ × ℂ} {a : M}
variable (D : PencilResolution e a s t)
variable {u : (H.power 2).sections}
variable (hu : H.intersectionNumber (finrank_eq_two e) H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber (finrank_eq_two e) C.reducedLine)
    (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s)
    (ha : commonZeros s t = {a})

include D hu hp hs hn ha

theorem eulerChar_eq_twelve (hK : Nonempty ((canonicalLine E M).Iso (H.power (-1)))) (hv : u.val a ≠ 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (PointBlowup e a)
    eulerChar (PointBlowup e a) = 12 := by
  let k := finBasisOfFinrankEq ℂ E (finrank_eq_two e)
  obtain ⟨i,v,he,_,_⟩ := exists_ramification_cubic hu hp hs hn ha hv hK k
  have hk : (canonicalLine E M).intersectionNumber (finrank_eq_two e) H = -1 := by
    obtain ⟨j⟩ := hK
    rw [j.intersectionNumber_left,intersectionNumber_power_left,hu,mul_one]
  exact D.eulerChar_eq_twelve_of_ramification hu hp hs hn ha hv k i he hK hk

theorem square_vanishes_at_base_of_betti (hK : Nonempty ((canonicalLine E M).Iso (H.power (-1))))
    (h₁ : firstBettiNumber M = 0) (h₂ : bettiNumber M 2 = 1)
    (w : (H.power 2).sections) : w.val a = 0 := by
  by_contra hw
  have hn₁₂ := D.eulerChar_eq_twelve hu hp hs hn ha hK hw
  have he : (4 : ℤ) = 12 := (eulerChar_eq_four_of_betti e a h₁ h₂).symm.trans hn₁₂
  norm_num at he

end ComplexGeometry.PointBlowup.PencilResolution
