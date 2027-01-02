module

public import ComplexGeometry.Surface.EllipticBundle.Period.BundlePeriods
import ComplexGeometry.Surface.EllipticBundle.Diagonal.DiagonalAction
import ComplexGeometry.Algebra.Lattice.Rotation.RotationSum
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The horizontal periods of a diagonal torus quotient

The horizontal period group contains the projected lattice and the
basic displacement. Its multiple by the order of the rotation is
contained in the horizontal axis of the original lattice.
-/

@[expose] public section

open Function Set

namespace ComplexGeometry

namespace DiagonalAction

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {n : ℕ} [NeZero n] [MulAction (rootsOfUnity n ℂ) X]
  {π : ℂ × ℂ → X} {q : X → Y} {L : Submodule ℤ (ℂ × ℂ)}
  {ζ : rootsOfUnity n ℂ} {b : ℂ}
  (hπ : ∀ x y, π x = π y ↔ x - y ∈ L)
  (ha : ∀ z w, π (z + b, (ζ.val : ℂ) * w) = ζ • π (z, w))
  (hζ : IsPrimitiveRoot (ζ.val : ℂ) n)
  (hq : IsQuotientCoveringMap q (rootsOfUnity n ℂ))

omit [TopologicalSpace X] [TopologicalSpace Y] in
include hπ in
theorem fst_mem (q : X → Y) (x : ℂ × ℂ) (hx : x ∈ L) :
    x.1 ∈ horizontalPeriods (q ∘ π) := by
  apply mem_horizontalPeriods_of_shift (f := fun w ↦ w + x.2)
    (fun w ↦ ⟨w - x.2, sub_add_cancel _ _⟩)
  intro z w
  apply congrArg q
  apply (hπ _ _).mpr
  simpa [Prod.mk_sub_mk] using hx

omit [NeZero n] in
include ha hq in
theorem shift_mem : b ∈ horizontalPeriods (q ∘ π) := by
  apply mem_horizontalPeriods_of_shift (f := fun w ↦ (ζ.val : ℂ) * w)
  · exact fun w ↦ ⟨(ζ.val : ℂ)⁻¹ * w, mul_inv_cancel_left₀ ζ.val.ne_zero _⟩
  · intro z w
    simp only [comp_apply, ha, hq.map_smul]

include hπ ha hζ hq in
theorem sub_mem_of_eq (x y : ℂ × ℂ) (h : (q ∘ π) x = (q ∘ π) y) :
    x.1 - y.1 ∈ horizontalPeriods (q ∘ π) := by
  obtain ⟨k, _, hk⟩ := (eq_iff hπ ha hζ hq x y).mp h
  have hfirst := fst_mem hπ q _ hk
  change x.1 - (y.1 + k • b) ∈ _ at hfirst
  rw [← sub_add_cancel (x.1 - y.1) (k • b), sub_sub]
  exact Submodule.add_mem _ hfirst ((horizontalPeriods (q ∘ π)).nsmul_mem (shift_mem ha hq) _)

include hπ ha hζ hq in
theorem horizontal_multiple_mem (hn : 1 < n) (z : ℂ) (hz : z ∈ horizontalPeriods (q ∘ π)) :
    (n • z, (0 : ℂ)) ∈ L := by
  have he : sliceImage (q ∘ π) z = sliceImage (q ∘ π) 0 := by
    simpa using (mem_translationPeriods.mp hz) 0
  have hm : (q ∘ π) (0, 0) ∈ sliceImage (q ∘ π) z := he ▸ (show
    (q ∘ π) (0, 0) ∈ sliceImage (q ∘ π) 0 from ⟨0, rfl⟩)
  obtain ⟨w, hw⟩ := hm
  obtain ⟨k, _, hk⟩ := (eq_iff hπ ha hζ hq (z, w) (0, 0)).mp hw
  have hfst := horizontal_multiple_mem_of_rotation L (hζ.ne_one hn)
    hζ.pow_eq_one (rotation_preserves hπ ha) _ hk
  have hmul := L.nsmul_mem (multiple_mem hπ ha) k
  change (n • (z - (0 + k • b)), (0 : ℂ)) ∈ L at hfst
  rw [zero_add, smul_sub, smul_comm n k b] at hfst
  have hh : (k • n • b, (0 : ℂ)) ∈ L := by
    simpa [Prod.smul_mk] using hmul
  simpa only [Prod.mk_add_mk, sub_add_cancel, add_zero] using L.add_mem hfst hh

end DiagonalAction

end ComplexGeometry
