module

public import ComplexGeometry.Topology.FibreBundle.Restriction.TubeCohomology
public import ComplexGeometry.Topology.FibreBundle.Restriction.TubeProper

/-!
# Surjectivity on every fibre from a dense set of fibres
-/

public section

open Filter Function Set
open scoped Topology
open TopologicalSpace

namespace ComplexGeometry

variable {X B Y : Type} [TopologicalSpace X] [TopologicalSpace B]
  [TopologicalSpace Y] [T1Space Y] (p : C(X, B)) (hp : IsProperMap p)
  {U : Opens B} (f : C(↥(fibreTube p.continuous U), Y))

include hp in
theorem surjective_inclusionInTube_of_dense {S : Set ↥U} (hd : Dense S)
    (hs : ∀ a ∈ S, Surjective (f.comp (inclusionInTube p a))) (b : U) :
    Surjective (f.comp (inclusionInTube p b)) := by
  intro y
  let q := tubeProjection p.continuous U
  let A : Set (fibreTube p.continuous U) := f ⁻¹' {y}
  have hclosed : IsClosed (q '' A) :=
    (isProperMap_tubeProjection p.continuous hp U).isClosedMap A
      (isClosed_singleton.preimage f.continuous)
  have hsub : S ⊆ q '' A := by
    intro a ha
    obtain ⟨x, hx⟩ := hs a ha y
    refine ⟨inclusionInTube p a x, ?_, ?_⟩
    · exact hx
    · apply Subtype.ext
      exact x.property
  have hb : b ∈ q '' A := hclosed.closure_eq ▸ (hd.mono hsub) b
  obtain ⟨v, hv, hqv⟩ := hb
  have hpv : p v.val = b.val := congrArg Subtype.val hqv
  refine ⟨⟨v.val, hpv⟩, ?_⟩
  have he : inclusionInTube p b ⟨v.val, hpv⟩ = v := Subtype.ext rfl
  change f (inclusionInTube p b ⟨v.val, hpv⟩) = y
  rw [he]
  exact hv

end ComplexGeometry
