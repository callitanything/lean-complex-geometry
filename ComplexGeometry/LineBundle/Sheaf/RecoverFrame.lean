module

public import ComplexGeometry.LineBundle.Frame.LocalFrame
public import ComplexGeometry.LineBundle.Sheaf.Basic
public import ComplexGeometry.LineBundle.Sheaf.FrameCover

/-!
# Recovering the original line from its module of sections

The transition functions agree on overlaps, even when the original
line cocycle assigned arbitrary values off those overlaps.
-/

@[expose] public noncomputable section

open TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (L : LineCocycle E X ι) {U V : Opens X}

theorem isFrame_of_ne_zero {s : L.sectionsOn U} (hs : ∀ x, s.val x ≠ 0) :
    HolomorphicModule.IsFrame L.moduleSheaf (U := U) s := by
  intro V h
  exact ((L.restrict V).frameEquiv (L.restrictSections h s)
    (fun x ↦ hs (Opens.inclusion h x))).bijective

def frameCover : HolomorphicModule.FrameCover L.moduleSheaf ι where
  domain := L.domain
  indexAt := L.indexAt
  mem_domain := L.mem_domain
  frame i := L.localFrame (le_refl (L.domain i))
  basis i := L.isFrame_of_ne_zero (L.localFrame_ne_zero (le_refl (L.domain i)))

theorem frameCover_factor {i j : ι} {x : X} (hi : x ∈ L.domain i) (hj : x ∈ L.domain j) :
    L.frameCover.line.factor i j x = L.factor i j x := by
  let W := L.domain i ⊓ L.domain j
  let y : W := ⟨x, hi, hj⟩
  let s := L.frameCover.frame i
  let h := L.frameCover.basis j
  let a : W ≤ L.domain i := inf_le_left
  let b : W ≤ L.domain j := inf_le_right
  change h.value s x = _
  rw [h.value_eq s a b y.property]
  have e := h.coeff_smul_frame b (HolomorphicModule.restrict L.moduleSheaf a s)
  apply mul_right_cancel₀ (L.localFrame_ne_zero b y)
  rw [← L.localFrame_change a b y]
  exact congrArg (fun t : L.sectionsOn W ↦ t.val y) e

end ComplexGeometry.LineCocycle
