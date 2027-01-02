module

public import ComplexGeometry.Manifold.Canonical.Section.PowerOperations
import Mathlib.Geometry.Manifold.Complex
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Plurigenera for a torsion canonical bundle

The argument uses the maximum principle on a compact connected complex manifold.
In the presence of a positive trivial power, every nonzero pluricanonical or
antipluricanonical section is a global frame. The corresponding dimension is one in
the trivial degrees and zero in every other degree.
-/

public section

open Module Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [CompactSpace M] [PreconnectedSpace M]
  {m : ℤ} {d : ℕ} {f g : M → ℂ}

/-- Sections of the zeroth power on a compact connected base are constant. -/
theorem eq_const_of_mem_canonicalPower_zero (hf : f ∈ canonicalPower E M 0) :
    ∃ c : ℂ, f = Function.const M c := by
  have h : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f := by
    intro p
    have hl := mem_canonicalPower_iff.mp hf p
    unfold powerCoeff at hl
    simp only [zpow_zero, one_mul] at hl
    exact hl.contMDiffAt ((chartAt E p).open_source.mem_nhds (mem_chart_source E p))
  exact (h.mdifferentiable (by simp)).exists_eq_const_of_compactSpace

/-- Dividing by a global frame gives a holomorphic function, hence a constant. -/
theorem proportional_to_frame (hf : f ∈ canonicalPower E M m)
    (hg : g ∈ canonicalPower E M m) (h : ∀ x, g x ≠ 0) : ∃ c : ℂ, c • g = f := by
  have hratio := mul_mem_canonicalPower hf (inv_mem_canonicalPower hg h)
  rw [add_neg_cancel] at hratio
  obtain ⟨c, hc⟩ := eq_const_of_mem_canonicalPower_zero hratio
  refine ⟨c, funext fun x ↦ ?_⟩
  have heq : f x * (g x)⁻¹ = c := congrFun hc x
  rw [Pi.smul_apply, smul_eq_mul, ← heq, mul_assoc, inv_mul_cancel₀ (h x), mul_one]

/-- A torsion canonical bundle cannot have a nonzero section of any power
which vanishes at some point. -/
theorem nowhere_zero_of_torsion (hd : 0 < d) (ht : (d : ℤ) ∈ trivialDegrees E M)
    (hf : f ∈ canonicalPower E M m) (hne : f ≠ 0) : ∀ x, f x ≠ 0 := by
  have hm : m * (d : ℤ) ∈ trivialDegrees E M := mem_trivialDegrees_of_dvd ht (dvd_mul_left _ _)
  obtain ⟨g, hg, hg0⟩ := mem_trivialDegrees_iff.mp hm
  obtain ⟨c, hc⟩ := proportional_to_frame (pow_mem_canonicalPower hf d) hg hg0
  have heq (x : M) : c * g x = f x ^ d := congrFun hc x
  have hc0 : c ≠ 0 := by
    intro he
    apply hne
    funext y
    exact of_not_not fun hy ↦ pow_ne_zero d hy (by rw [← heq, he, zero_mul])
  intro x hx
  exact mul_ne_zero hc0 (hg0 x) (by rw [heq, hx, zero_pow hd.ne'])

/-- Vanishing of the entire section space in each nontrivial degree. -/
theorem canonicalPower_eq_bot_of_torsion (hd : 0 < d) (ht : (d : ℤ) ∈ trivialDegrees E M)
    (hm : m ∉ trivialDegrees E M) : canonicalPower E M m = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  by_contra hne
  exact hm (mem_trivialDegrees_iff.mpr ⟨f, hf, nowhere_zero_of_torsion hd ht hf hne⟩)

variable [Nonempty M]

/-- A global frame spans the section space, with no torsion hypothesis. -/
theorem finrank_canonicalPower_of_frame (hm : m ∈ trivialDegrees E M) :
    finrank ℂ (canonicalPower E M m) = 1 := by
  obtain ⟨g, hg, h⟩ := mem_trivialDegrees_iff.mp hm
  have hne : (⟨g, hg⟩ : canonicalPower E M m) ≠ 0 := by
    obtain ⟨x⟩ := ‹Nonempty M›
    exact fun he ↦ h x (congrFun (congrArg Subtype.val he) x)
  apply (finrank_eq_one_iff_of_ne_zero' _ hne).mpr
  rintro ⟨f, hf⟩
  obtain ⟨c, hc⟩ := proportional_to_frame hf hg h
  exact ⟨c, Subtype.ext hc⟩

open scoped Classical in
/-- The dimension in every integral degree for a torsion canonical bundle. -/
theorem finrank_canonicalPower_of_torsion (hd : 0 < d) (ht : (d : ℤ) ∈ trivialDegrees E M)
    (m : ℤ) : finrank ℂ (canonicalPower E M m) = if m ∈ trivialDegrees E M then 1 else 0 := by
  split
  · exact finrank_canonicalPower_of_frame ‹_›
  · rw [canonicalPower_eq_bot_of_torsion hd ht ‹_›, finrank_bot]

end ComplexGeometry
