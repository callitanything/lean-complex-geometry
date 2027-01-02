module

public import ComplexGeometry.Fibration.VerticalDivisor.VerticalDirectImage
public import ComplexGeometry.Fibration.Evaluation.Floor.FloorDivisor
import ComplexGeometry.Divisor.Residual.ResidualRestriction

/-!
# The vertical section remaining after removing whole fibers

It is a section of a Hom line. Its product with the distinguished
pullback section is exactly the original tensor power.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p}
  [T1Space B] {q : B → ℚ} (ho : IsOpenMap p) (hc : IsClosedMap p) (hs : Surjective p)
  (h : ∀ b, HasFiberRatioAt hp u b (q b)) (k : ℕ)

/-- Remove the whole fibers of the floor divisor. -/
def floorRemainderLine : LineCocycle E M (B × ι) :=
  ((CurveDivisor.line (floorDivisor ho hc hs h k)).pullback hp).homLine (L.power k)

def floorRemainder : (floorRemainderLine ho hc hs h k).sections :=
  verticalMap hp ho (floorDivisor_nonneg ho hc hs h k)
    (hasVerticalOrderAt_floorDivisor ho hc hs h k)

theorem floorRemainder_spec :
    (show ((CurveDivisor.line (floorDivisor ho hc hs h k)).pullback hp).Hom (L.power k) from
      floorRemainder ho hc hs h k).mapSections
      ((CurveDivisor.line (floorDivisor ho hc hs h k)).pullbackSections hp
      (CurveDivisor.canonicalSection _ (floorDivisor_nonneg ho hc hs h k))) = L.powSection u k := by
  exact verticalMap_spec hp ho (floorDivisor_nonneg ho hc hs h k)
    (hasVerticalOrderAt_floorDivisor ho hc hs h k)

theorem floorRemainder_ne_zero_of_ne_zero {x : M} (hx : u.val x ≠ 0) :
    (floorRemainder ho hc hs h k).val x ≠ 0 := by
  intro hz
  have hh := congrFun (congrArg Subtype.val (floorRemainder_spec ho hc hs h k)) x
  change (floorRemainder ho hc hs h k).val x *
    ((CurveDivisor.line (floorDivisor ho hc hs h k)).pullbackSections hp
      (CurveDivisor.canonicalSection _ (floorDivisor_nonneg ho hc hs h k))).val x = u.val x ^ k at hh
  rw [hz, zero_mul] at hh
  exact pow_ne_zero k hx hh.symm

theorem floorRemainder_ne_zero [Nonempty M] :
    floorRemainder ho hc hs h k ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨U, hb, hchart, t, ht, htval, w, hw, hres⟩ := (h (p x)).order ho hc hs 1
  let _ : Nonempty (fiberTube hp.continuous U) := ⟨⟨x, hb⟩⟩
  obtain ⟨y, hy⟩ := (dense_parameter_on_tube hp ho ht).nonempty
  have hw0 := hres.ne_zero hy
  have hh := congrFun (congrArg Subtype.val hw) y
  have hu : u.val y.val ≠ 0 := by
    intro hz
    change u.val y.val ^ 1 = (holomorphicPullback (contMDiff_tubeProjection hp U) t y) ^
      ⌊(1 : ℚ) * q (p x)⌋₊ * w.val y at hh
    rw [hz, zero_pow (by norm_num)] at hh
    exact (mul_ne_zero (pow_ne_zero _ hy) hw0) hh.symm
  intro hz
  exact floorRemainder_ne_zero_of_ne_zero ho hc hs h k hu (congrFun (congrArg Subtype.val hz) y.val)

end ComplexGeometry.LineCocycle
