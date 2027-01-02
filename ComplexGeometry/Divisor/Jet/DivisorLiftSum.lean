module

import ComplexGeometry.Divisor.Jet.DivisorLiftNumerator
public import ComplexGeometry.Fibration.Residue.Sum.StructureResidueSum
public import ComplexGeometry.Fibration.Residue.PrincipalParts.Sequence
public import ComplexGeometry.Sheaf.StructureResolution.StructureLift

/-!
# Indexing the residue sum by the points of a divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality
open HolomorphicOpen

namespace StructureResolution

variable {X : Type} [TopologicalSpace X] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  {T : Opens X} {V : Opens T}

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

open LineCocycle

variable {ι : Type} {L : LineCocycle E T ι} {s : L.sections}
  {q : ∀ y, moduleStalk (quotient E X) y}
  {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  {k : C → T} (hk : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ k)
  {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  {j : D → T} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hs : IsDefiningSection s (range j))
  (he : Topology.IsClosedEmbedding j)
  (hd : ∀ y, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  (t : (L.pullback hj).sectionsOn (fiberTube hj.continuous V))

include hs he hd in
/-- Sum over the points of the divisor above a curve, allowing any formula
for the simple residues at the intersection points. -/
theorem IsLift.hasResidueSum (hV : ∀ z, k z ∈ V) (hi : Function.Injective k)
    (h : IsLift (principalPartsInclusion s) (L.pullbackUnit hj) (V := V) t q)
    (η : (canonicalLine ℂ C).sections) (S : Finset D) (hS : ∀ y, y ∈ S ↔ ∃ z, k z = j y)
    (c : D → ℂ)
    (hc : ∀ z y (_ : k z = j y) (hy : j y ∈ V),
      sectionDifferential (L.pullbackSections hk s) z 1 ≠ 0 ∧
      η.val z * t.val ⟨y,hy⟩ / sectionDifferential (L.pullbackSections hk s) z 1 = c y) :
    HasResidueSum q (Subtype.val ∘ k) η.val (∑ y ∈ S, c y) := by
  classical
  obtain ⟨a,ha,hr⟩ := h.exists_numerator hk hj hs he hd t hV
  choose m hm using fun y : S ↦ (hS y.val).mp y.property
  have hm' : Function.Injective m := by
    intro y y' hy
    exact Subtype.ext (he.injective ((hm y).symm.trans ((congrArg k hy).trans (hm y'))))
  let l : S ↪ C := ⟨m,hm'⟩
  have hv (y : S) : j y.val ∈ V := by rw [← hm]; exact hV _
  refine ⟨η.property,ι,_,L.pullbackSections hk s,a,S.attach.map l,hr,?_,?_,?_⟩
  · intro z
    rw [pullbackSections_apply,hs.zero_iff,Finset.mem_map]
    constructor
    · rintro ⟨y,_,rfl⟩
      exact ⟨y.val,(hm y).symm⟩
    · rintro ⟨y,hy⟩
      have hys := (hS y).mpr ⟨z,hy.symm⟩
      exact ⟨⟨y,hys⟩,Finset.mem_attach _ _,hi ((hm _).trans hy)⟩
  · intro z hz
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hz
    exact (hc _ _ (hm y) (hv y)).1
  · rw [Finset.sum_map,← S.sum_attach]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [ha (l y) ⟨y.val,hv y⟩ (hm y)]
    exact (hc _ _ (hm y) (hv y)).2

end StructureResolution

end ComplexGeometry
