module

import ComplexGeometry.LineBundle.Section.Compact
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.LineBundle.Tensor.Iso
public import ComplexGeometry.LineBundle.Section.Trivial

/-!
# Opposite sections and maps on a compact connected base

Nonzero maps of two line bundles in both directions force an isomorphism,
even when neither line has a global frame.
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ ν : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [PreconnectedSpace M]

theorem Hom.comp_ne_zero {a : L.Hom K} {b : K.Hom L} (ha : a ≠ 0) (hb : b ≠ 0) :
    b.comp a ≠ 0 := by
  intro he
  apply hb
  apply eq_of_dense (dense_nonzero ha)
  intro x hx
  have hh := congrFun (congrArg Subtype.val he) x
  change b.val x * a.val x = 0 at hh
  exact (mul_eq_zero.mp hh).resolve_right hx

variable [CompactSpace M]

theorem Hom.nowhere_zero_of_opposite {a : L.Hom K} {b : K.Hom L} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∀ x, a.val x ≠ 0 := by
  have htriv : (L.homLine L).IsTrivial :=
    L.dualTensor.isTrivial_iff.mpr (isTrivial_trivial E M)
  have htor : (L.homLine L).IsTorsion := ⟨1, by decide, by simpa using htriv⟩
  have hnon := htor.nowhere_zero (Hom.comp_ne_zero ha hb)
  intro x hx
  apply hnon x
  simp [Hom.comp_apply, hx]

theorem isTrivial_of_opposite {s : L.sections} {t : (L.power (-1)).sections}
    (hs : s ≠ 0) (ht : t ≠ 0) : L.IsTrivial := by
  have htriv : (L.homLine L).IsTrivial :=
    L.dualTensor.isTrivial_iff.mpr (isTrivial_trivial E M)
  have htor : (L.homLine L).IsTorsion := ⟨1, by decide, by simpa using htriv⟩
  let v : (L.homLine L).sections := (L.power (-1)).tensorSections L t s
  have hv : v ≠ 0 := by
    intro hz
    apply hs
    apply (L.power (-1)).tensorSections_injective L ht
    simpa [v] using hz
  refine ⟨s, ?_⟩
  intro x hx
  apply htor.nowhere_zero hv x
  change t.val x * s.val x = 0
  rw [hx, mul_zero]

variable [Nonempty M]

theorem nonempty_iso_iff_nontrivial_hom :
    Nonempty (L.Iso K) ↔ Nontrivial (L.Hom K) ∧ Nontrivial (K.Hom L) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    refine ⟨nontrivial_of_ne e.hom 0 ?_, nontrivial_of_ne e.symm.hom 0 ?_⟩
    · intro he
      exact e.ne_zero x (congrFun (congrArg Subtype.val he) x)
    · intro he
      exact e.symm.ne_zero x (congrFun (congrArg Subtype.val he) x)
  · rintro ⟨hL, hK⟩
    let := hL
    let := hK
    obtain ⟨a, ha⟩ := exists_ne (0 : L.Hom K)
    obtain ⟨b, hb⟩ := exists_ne (0 : K.Hom L)
    exact ⟨⟨a, Hom.nowhere_zero_of_opposite ha hb⟩⟩

theorem isTrivial_iff_nontrivial_opposite :
    L.IsTrivial ↔ Nontrivial L.sections ∧ Nontrivial (L.power (-1)).sections := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := isTrivial_power h (-1)
    obtain ⟨s, hs⟩ := h
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    refine ⟨nontrivial_of_ne s 0 ?_, nontrivial_of_ne t 0 ?_⟩
    · intro he
      exact hs x (congrFun (congrArg Subtype.val he) x)
    · intro he
      exact ht x (congrFun (congrArg Subtype.val he) x)
  · rintro ⟨hL, hD⟩
    let := hL
    let := hD
    obtain ⟨s, hs⟩ := exists_ne (0 : L.sections)
    obtain ⟨t, ht⟩ := exists_ne (0 : (L.power (-1)).sections)
    exact isTrivial_of_opposite hs ht

end ComplexGeometry.LineCocycle
