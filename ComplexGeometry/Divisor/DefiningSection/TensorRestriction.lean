module

public import ComplexGeometry.Divisor.DefiningSection.DefiningDivision
public import ComplexGeometry.LineBundle.Tensor.Adjoint
public import ComplexGeometry.LineBundle.Pullback.Basic

/-!
# Injectivity of restriction after adding one smooth divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {κ F G Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  [TopologicalSpace Y] [ChartedSpace G Y] {i : Y → X}
  {A : LineCocycle E X κ} {s : A.sections} {S : Set X}

theorem IsDefiningSection.injective_tensor_restriction (hs : IsDefiningSection s S)
    (e : E ≃ₗ[ℂ] F × ℂ) (hi : ContMDiff 𝓘(ℂ,G) 𝓘(ℂ,E) ∞ i) (hr : S ⊆ range i)
    (hL : Subsingleton L.sections) :
    Injective ((A.tensor L).pullbackSections hi) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro t ht
  have hd : DividesSection s t := by
    apply (hs.dividesSection_iff e).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := hr hx
    exact congrArg (fun u : ((A.tensor L).pullback hi).sections ↦ u.val y) ht
  obtain ⟨v,rfl⟩ := hd
  have hv : v = 0 := (A.tensorHomInsertion L).sectionsEquiv.symm.injective
    (Subsingleton.elim _ _)
  apply Subtype.ext
  funext x
  rw [Hom.mapSections_apply,hv]
  exact zero_mul _

end ComplexGeometry.LineCocycle
