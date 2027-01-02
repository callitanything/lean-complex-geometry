module

public import ComplexGeometry.LineBundle.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Gluing coefficients on a refinement of the line cover

The index of the chosen frame may be repeated on several patches.
The preferred frame need not be constant on any of them.
-/

public section

open Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M κ ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] (L : LineCocycle E M κ)

theorem existsUnique_section_of_coefficients (U : ι → Set M) (j : ι → κ) (f : ι → M → ℂ)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (hd : ∀ i, U i ⊆ L.domain (j i))
    (hf : ∀ i, ∀ x ∈ U i, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (f i) x)
    (he : ∀ i k, ∀ x ∈ U i, x ∈ U k → f i x = L.factor (j k) (j i) x * f k x) :
    ∃! s : L.sections, ∀ i, ∀ x ∈ U i, L.coeff s.val (j i) x = f i x := by
  classical
  choose k hk using hc
  let v : M → ℂ := fun x ↦ L.factor (j (k x)) (L.indexAt x) x * f (k x) x
  have hv (i : ι) (x : M) (hx : x ∈ U i) :
      v x = L.factor (j i) (L.indexAt x) x * f i x := by
    have hchange := he (k x) i x (hk x) hx
    have hcomp := L.comp (j i) (j (k x)) (L.indexAt x) x
      (hd i hx) (hd (k x) (hk x)) (L.mem_domain x)
    dsimp [v]
    rw [hchange, ← mul_assoc, ← hcomp]
  have hcoeff (i : ι) (x : M) (hx : x ∈ U i) : L.coeff v (j i) x = f i x := by
    unfold coeff
    rw [hv i x hx, ← mul_assoc]
    have hcomp := L.comp (j i) (L.indexAt x) (j i) x
      (hd i hx) (L.mem_domain x) (hd i hx)
    rw [L.self (j i) x (hd i hx)] at hcomp
    rw [← hcomp, one_mul]
  have hvsec : v ∈ L.sections := by
    apply (L.mem_sections_iff_at_index).mpr
    intro x
    let i := k x
    have hx : x ∈ U i := hk x
    have hi : x ∈ L.domain (j i) := hd i hx
    have hj : x ∈ L.domain (L.indexAt x) := L.mem_domain x
    have hreg := (L.regular (j i) (L.indexAt x) x ⟨hi, hj⟩).contMDiffAt
      (((L.domain (j i)).isOpen.inter (L.domain (L.indexAt x)).isOpen).mem_nhds ⟨hi, hj⟩)
    apply (hreg.mul (hf i x hx)).congr_of_eventuallyEq
    filter_upwards [(ho i).mem_nhds hx,
      (L.domain (L.indexAt x)).isOpen.mem_nhds hj] with y hy hyj
    rw [L.coeff_change v (hd i hy) hyj, hcoeff i y hy]
    rfl
  refine ⟨⟨v, hvsec⟩, ?_, ?_⟩
  · intro i x hx
    exact hcoeff i x hx
  · intro s hs
    apply Subtype.ext
    funext x
    let i := k x
    have hi : x ∈ U i := hk x
    have hh := hs i x hi
    have hv' := hcoeff i x hi
    have heq : L.coeff s.val (j i) x = L.coeff v (j i) x := hh.trans hv'.symm
    unfold coeff at heq
    exact (mul_left_cancel₀ (L.factor_ne_zero (L.mem_domain x) (hd i hi))) heq

end ComplexGeometry.LineCocycle
