module

public import ComplexGeometry.Sheaf.StructureResolution.Basic
import ComplexGeometry.Fibration.Residue.Sum.PrincipalPartResidueSum
public import ComplexGeometry.Fibration.Residue.Sum.PrincipalPartDifferential

/-!
# A residue value for an ambient first-image representative
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

namespace StructureResolution

variable {X : Type} [TopologicalSpace X] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  {q : ∀ y, moduleStalk (quotient E X) y}
  {i : C → X} {η : C → ℂ} {z w : ℂ}

/-- A residue sum obtained by a simple divisor presentation. Keeping the
coefficient function visible permits comparison in any two frames. -/
def HasResidueSum (q : ∀ y, moduleStalk (quotient E X) y)
    (i : C → X) (η : C → ℂ) (z : ℂ) : Prop :=
  η ∈ (canonicalLine ℂ C).sections ∧
  ∃ (ι : Type) (L : LineCocycle ℂ C ι) (s : L.sections) (a : C → ℂ) (S : Finset C),
    RepresentsPrincipalParts (inclusion E X) (projection E X) q i s a ∧
    (∀ x, x ∈ S ↔ s.val x = 0) ∧ (∀ x ∈ S, sectionDifferential s x 1 ≠ 0) ∧
    ∑ x ∈ S, η x * a x / sectionDifferential s x 1 = z

theorem HasResidueSum.smul (h : HasResidueSum q i η z) (c : ℂ) :
    HasResidueSum q i (fun x ↦ c * η x) (c * z) := by
  obtain ⟨he,ι,L,s,a,S,hr,hS,hd,rfl⟩ := h
  refine ⟨(canonicalLine ℂ C).sections.smul_mem c he,ι,L,s,a,S,hr,hS,hd,?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [mul_assoc,mul_div_assoc]

theorem HasResidueSum.unique [CompactSpace C] [T2Space C]
    (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) (hz : HasResidueSum q i η z)
    (hw : HasResidueSum q i η w) : z = w := by
  obtain ⟨he,_,L,s,a,S,ha,hS,hs,rfl⟩ := hz
  obtain ⟨_,_,K,t,b,T,hb,hT,ht,rfl⟩ := hw
  exact RepresentsPrincipalParts.sum_eq (StructureResolution.exact E X) hi ha hb
    S T hS hT hs ht ⟨η,he⟩

end StructureResolution

end ComplexGeometry
