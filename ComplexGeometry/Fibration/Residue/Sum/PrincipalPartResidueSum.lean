module

public import ComplexGeometry.Fibration.Residue.Sum.PrincipalPartDifferential
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Theorem

/-!
# Residue comparison from a common quotient on a compact curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {J Q : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V : Opens X} {x : X}

local notation "OX" => SheafOfModules.unit (holomorphicStructureSheaf E X)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {f : SheafOfModules.unit (holomorphicStructureSheaf E X) ⟶ J} [Mono f]
  {g : J ⟶ Q} {q : ∀ y, moduleStalk Q y}
  {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  {i : C → X} {a b : C → ℂ} {x' : C}
  {ι κ : Type*} {L : LineCocycle ℂ C ι} {K : LineCocycle ℂ C κ}
  {s : L.sections} {t : K.sections}

open TauCeti.RiemannSurface LineCocycle

variable [CompactSpace C] [T2Space C]

/-- Two principal parts with common quotient germs give the same residue
sum. The compact curve need not be connected, and poles may coincide. -/
theorem RepresentsPrincipalParts.sum_eq
    {h : f ≫ g = 0} (hsq : (ShortComplex.mk f g h).Exact)
    (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)
    (ha : RepresentsPrincipalParts f g q i s a) (hb : RepresentsPrincipalParts f g q i t b)
    (S T : Finset C) (hS : ∀ z, z ∈ S ↔ s.val z = 0) (hT : ∀ z, z ∈ T ↔ t.val z = 0)
    (hs : ∀ z ∈ S, sectionDifferential s z 1 ≠ 0)
    (ht : ∀ z ∈ T, sectionDifferential t z 1 ≠ 0)
    (η : (canonicalLine ℂ C).sections) :
    ∑ z ∈ S, η.val z * a z / sectionDifferential s z 1 =
      ∑ z ∈ T, η.val z * b z / sectionDifferential t z 1 := by
  classical
  obtain ⟨ξ,hξ,he⟩ := RepresentsPrincipalParts.exists_differential_sub hsq hi ha hb
    (fun z hz ↦ hs z ((hS z).mpr hz)) (fun z hz ↦ ht z ((hT z).mpr hz)) η
  have hh : ∀ z ∉ S ∪ T, ξ.HolomorphicAt z := by
    intro z hz
    rw [Finset.mem_union,hS,hT,not_or] at hz
    exact hξ z hz.1 hz.2
  have h₁ : (S ∪ T).filter (fun z ↦ s.val z = 0) = S := by
    ext z
    rw [Finset.mem_filter,Finset.mem_union,← hS]
    tauto
  have h₂ : (S ∪ T).filter (fun z ↦ t.val z = 0) = T := by
    ext z
    rw [Finset.mem_filter,Finset.mem_union,← hT]
    tauto
  have hz := OneForm.sum_residue_eq_zero_of_forall_notMem (S ∪ T) hh
  simp only [he,Finset.sum_sub_distrib,← Finset.sum_filter,h₁,h₂] at hz
  exact sub_eq_zero.mp hz

end ComplexGeometry
