module

public import ComplexGeometry.Surface.Inoue.Upper.Quotient
public import ComplexGeometry.Topology.Lattice.LatticeCoordinates

/-!
# Compact representatives in real coordinates on each height level
-/

public section

open Function Set

namespace ComplexGeometry.UpperExtension

open InouePlane

variable (d : UpperExtension)

theorem compact_of_coordinates {E : Type*} [TopologicalSpace E]
    (f : InouePlane → E) (r : ℝ × E → ℂ × ℂ) (hr : Continuous r)
    (hi : ∀ z : ℝ × E, (r z).1.im = z.1)
    (he : ∀ x : InouePlane, r (height x, f x) = x.val)
    {C : Set E} (hc : IsCompact C)
    (hs : ∀ x : InouePlane, ∃ l ∈ d.level, f (l • x) ∈ C) :
    CompactSpace d.Surface := by
  let K := r '' (Icc 1 d.step.a ×ˢ C)
  have hk : IsCompact K := (isCompact_Icc.prod hc).image hr
  have hm : K ⊆ inoueDomain := by
    rintro _ ⟨z, hz, rfl⟩
    change 0 < (r z).1.im
    rw [hi]
    exact lt_of_lt_of_le one_pos hz.1.1
  apply d.compact_of_level
  refine ⟨(Subtype.val : InouePlane → ℂ × ℂ) ⁻¹' K, ?_, fun x hx ↦ ?_⟩
  · rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,
      image_preimage_eq_of_subset (show K ⊆ range (Subtype.val : InouePlane → ℂ × ℂ) from
        fun z hz ↦ ⟨⟨z, hm hz⟩, rfl⟩)]
    exact hk
  obtain ⟨l, hl, h⟩ := hs x
  refine ⟨l, hl, ⟨(height (l • x), f (l • x)), ⟨?_, h⟩, he _⟩⟩
  rwa [height_smul, (d.diagonal_eq hl).1, one_mul]

end ComplexGeometry.UpperExtension
