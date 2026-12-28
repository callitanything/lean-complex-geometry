module

public import ComplexGeometry.LineBundle.Picard.Pullback
public import ANNS.ChapterI.GaugeClasses
public import ANNS.ChapterI.CousinPullback

/-!
# The continuous line underlying a holomorphic cocycle

ANNS uses the transition from chart j to chart i. In the holomorphic
presentation the coefficient of a section in frame i is therefore
obtained by multiplying its coefficient in frame j by factor j i.
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace ANNS.CousinData
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

namespace LineCocycle

/-- A total unit-valued function used only on the open set where its
argument is nonzero. -/
def asUnit (z : ℂ) : ℂˣ := if h : z ≠ 0 then Units.mk0 z h else 1

theorem asUnit_val {z : ℂ} (h : z ≠ 0) : (asUnit z).val = z := by
  rw [asUnit,dite_eq_left h]
  rfl

theorem continuousOn_asUnit {X : Type*} [TopologicalSpace X] {s : Set X} {v : X → ℂ}
    (hc : ContinuousOn v s) (hn : ∀ x ∈ s, v x ≠ 0) : ContinuousOn (asUnit ∘ v) s :=
  Units.isEmbedding_val₀.continuousOn_iff.mpr (hc.congr fun x hx ↦ asUnit_val (hn x hx))

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] (L : LineCocycle E M ι) (K : LineCocycle E M κ)

def continuousCocycle : Cocycle ι M ℂˣ where
  U i := L.domain i
  isOpen_U i := (L.domain i).isOpen
  cover x := ⟨_,L.mem_domain x⟩
  transition i j := asUnit ∘ L.factor j i
  continuousOn_transition i j := continuousOn_asUnit
    ((L.regular j i).continuousOn.mono (fun _ h ↦ ⟨h.2,h.1⟩))
    (fun _ h ↦ L.factor_ne_zero h.2 h.1)
  cocycle i j k x hi hj hk := by
    apply Units.ext
    simp only [Units.val_mul,comp_apply,asUnit_val (L.factor_ne_zero hj hi),
      asUnit_val (L.factor_ne_zero hk hj),asUnit_val (L.factor_ne_zero hk hi)]
    exact (L.comp k j i x hk hj hi).symm

theorem continuousCocycle_val {x : M} {i j : ι} (hi : x ∈ L.domain i) (hj : x ∈ L.domain j) :
    (L.continuousCocycle.transition i j x).val = L.factor j i x :=
  asUnit_val (L.factor_ne_zero hj hi)

theorem continuousCocycle_coeff {x : M} {i j : ι} (hi : x ∈ L.domain i) (hj : x ∈ L.domain j)
    (s : M → ℂ) : L.coeff s i x = (L.continuousCocycle.transition i j x).val * L.coeff s j x := by
  rw [L.continuousCocycle_val hi hj,L.coeff_change s hj hi]

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace N] [ChartedSpace F N] {f : N → M}
  (hf : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ f)

theorem continuousCocycle_pullback :
    (L.pullback hf).continuousCocycle =
      L.continuousCocycle.pullback (⟨f,hf.continuous⟩ : C(N,M)) := rfl

end LineCocycle

end ComplexGeometry
