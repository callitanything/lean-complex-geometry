module

import ComplexGeometry.Topology.Map.Connected.DenseFibers
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Algebra

/-!
# Connectedness at the missing value of a function proper onto its image
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {X : Type*} [TopologicalSpace X]

theorem isPreconnected_fiber_of_ne [T2Space X] {f : X → ℂ}
    (hf : IsOpenMap f) (hp : IsProperMap (Set.rangeFactorization f)) (b : ℂ)
    (h : ∀ z, z ≠ b → IsPreconnected (f ⁻¹' {z})) : IsPreconnected (f ⁻¹' {b}) := by
  by_cases hb : b ∈ range f
  · let q : range f := ⟨b, hb⟩
    have ho : IsOpenMap (Set.rangeFactorization f) := hf.codRestrict _
    have hd : Dense ((Subtype.val : range f → ℂ) ⁻¹' ({b}ᶜ : Set ℂ)) :=
      (dense_compl_singleton b).preimage hf.isOpen_range.isOpenMap_subtypeVal
    have hdf : Dense {z : range f | IsPreconnected (Set.rangeFactorization f ⁻¹' {z})} := by
      apply hd.mono
      intro z hz
      have hz' : z.val ≠ b := by simpa using hz
      have he : Set.rangeFactorization f ⁻¹' {z} = f ⁻¹' {z.val} := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff]
        rfl
      change IsPreconnected (Set.rangeFactorization f ⁻¹' {z})
      rw [he]
      exact h z.val hz'
    have hh := isPreconnected_fiber_of_dense hp ho hdf q
    have he : Set.rangeFactorization f ⁻¹' {q} = f ⁻¹' {b} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff]
      rfl
    rw [he] at hh
    exact hh
  · have he : f ⁻¹' {b} = ∅ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      exact fun hx ↦ hb ⟨x, hx⟩
    rw [he]
    exact isPreconnected_empty

end ComplexGeometry
