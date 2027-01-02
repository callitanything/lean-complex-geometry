module

import ComplexGeometry.Divisor.Equation.LocalDivisibility
public import ComplexGeometry.LineBundle.Morphism.Divisibility
import ComplexGeometry.LineBundle.Section.DenseExtension
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Checking divisibility on neighborhoods of the zero set

Where a section is a frame any other section is divisible by it.
At each of its zeros a quotient need only be given on some open
neighborhood. Density makes the quotients agree.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  {κ : Type*} {K : LineCocycle E M κ} {s : K.sections}

theorem dividesSection_of_nowhere_zero (hu : ∀ x, u.val x ≠ 0) (s : K.sections) :
    DividesSection u s := by
  apply dividesSection_of_local (show Dense {x | u.val x ≠ 0} from by
    exact dense_univ.mono (by intro x hx; exact hu x))
  intro x
  let i := L.indexAt x
  let j := K.indexAt x
  let f := L.coeff u.val i
  let g := K.coeff s.val j
  have hi := (L.domain i).isOpen.mem_nhds (L.mem_domain x)
  have hj := (K.domain j).isOpen.mem_nhds (K.mem_domain x)
  have hf : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f z := by
    filter_upwards [hi] with z hz
    exact (((L.mem_sections_iff.mp u.property) i z hz).contMDiffAt
      ((L.domain i).isOpen.mem_nhds hz))
  have hg : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ g z := by
    filter_upwards [hj] with z hz
    exact (((K.mem_sections_iff.mp s.property) j z hz).contMDiffAt
      ((K.domain j).isOpen.mem_nhds hz))
  have hn : ∀ᶠ z in 𝓝 x, f z ≠ 0 := by
    filter_upwards [hi] with z hz
    exact fun h ↦ hu z ((L.coeff_eq_zero_iff u.val hz).mp h)
  refine ⟨fun z ↦ g z / f z, ?_, ?_⟩
  · filter_upwards [hf, hg, hn] with z hfz hgz hnz
    exact hgz.div₀ hfz hnz
  · filter_upwards [hn] with z hz
    exact (div_mul_cancel₀ (g z) hz).symm

theorem dividesSection_of_locally (hd : Dense {x | u.val x ≠ 0})
    (h : ∀ x, ∃ U : Opens M, x ∈ U ∧ DividesSection (L.toOpen U u) (K.toOpen U s)) :
    DividesSection u s := by
  let f : M → ℂ := fun x ↦ s.val x / u.val x
  have hh : ∀ x : M, ∃ (U : Opens M) (_ : x ∈ U)
      (a : (L.homLine K).sectionsOn U),
      ∀ y : U, y.val ∈ {x | u.val x ≠ 0} → a.val y = f y.val := by
    intro x
    obtain ⟨U, hx, a, ha⟩ := h x
    refine ⟨U, hx, a, ?_⟩
    intro y hy
    have he := congrFun (congrArg Subtype.val ha) y
    change a.val y * u.val y.val = s.val y.val at he
    exact (eq_div_iff hy).mpr he
  obtain ⟨a, ha, _⟩ := (L.homLine K).existsUnique_section_of_dense_local hd hh
  refine ⟨a, ?_⟩
  apply K.eq_of_dense hd
  intro x hx
  change a.val x * u.val x = s.val x
  rw [ha hx]
  exact div_mul_cancel₀ _ hx

theorem dividesSection_of_open (hd : Dense {x | u.val x ≠ 0}) {U : Opens M}
    (hU : ∀ x, u.val x = 0 → x ∈ U)
    (h : DividesSection (L.toOpen U u) (K.toOpen U s)) :
    DividesSection u s := by
  apply dividesSection_of_locally hd
  intro x
  by_cases hx : u.val x = 0
  · exact ⟨U, hU x hx, h⟩
  · let V : Opens M := ⟨{y | u.val y ≠ 0}, L.isOpen_nonzero u⟩
    refine ⟨V, hx, ?_⟩
    exact dividesSection_of_nowhere_zero (fun y ↦ y.property) (K.toOpen V s)

end ComplexGeometry.LineCocycle
